module
public import Span

/-!
# A two-return orbit on a cut

Six versions, three long ones. Each of the long paths has one old edge.
The others leave the two vertices isolated. Version 0 omits every
return. Version 1 cuts at boundary 4. Version 2 witnesses the path
from 2 to 4. There is no assumption about PhaseEvidence in this file.
-/
@[expose] public section
namespace MISR.Walk.Opened.Test

abbrev Copy := Int × Bool × Bool
def slot (x : Int) (r : Bool) : Copy := (x,r,true)
def middle (x : Int) (r : Bool) : Copy := (x,r,false)
def oldEdge (x : Int) (r : Bool) := (middle x r, middle x (!r))

def matching : Matching Copy where
  opp c := (c.1,c.2.1,!c.2.2)
  mate c := if c.2.2 then none else some (middle c.1 (!c.2.1))

def oldOffers : Offers Copy := fun i w =>
  w = [] ∨ (i < 3 ∧ ∃ x r, w = [oldEdge x r])

def flagged : Classifier Copy := fun e =>
  e.1.2.2 && e.2.2.2 && (e.1.2.1 != e.2.2.1) &&
    (if e.1.2.1 then e.1.1 + 1 == e.2.1 else e.2.1 + 1 == e.1.1)

def P : Versions 6 where
  size := 3
  atIdx k := k
  distinct _ _ _ _ he := he
  valid := by intros; omega

def atlas : Atlas Int Copy Unit 6 oldOffers matching flagged where
  grid _ := Grid.unitTranslation
  width _ := 6
  positive _ := by decide
  pin _ r x := slot x r
  unique := by
    intro b b' r r' x y i j _ _ _ _ he
    simp [slot] at he
    exact ⟨Subsingleton.elim _ _,he.2,he.1⟩
  prim _ x := [oldEdge x false]
  d _ := 1
  empty _ _ := Or.inl rfl
  reverse := by
    rintro j _ v (rfl|⟨hj,x,r,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hj,x,!r,by cases r <;> rfl⟩
  seen := fun _ => ⟨0,by decide,Or.inr ⟨by decide,0,false,rfl⟩⟩
  span _ j := if j < 3 then 1 else 0
  first := by
    intro b i x _ _ j _
    constructor
    · by_cases h : j < 3
      · exact ⟨[oldEdge x false],Or.inr ⟨h,x,false,rfl⟩,
          ⟨rfl,rfl,True.intro⟩,by simp [h]⟩
      · exact ⟨[],Or.inl rfl,True.intro,by simp [h]⟩
    · rintro v (rfl|⟨h,y,r,rfl⟩) _
      · exact Nat.zero_le _
      · simp [h]
  old := by
    intro b i x _ _ r
    have eq : (if r then back [oldEdge x false] else [oldEdge x false]) = [oldEdge x r] :=
      by cases r <;> rfl
    dsimp only
    rw [eq]
    exact ⟨rfl,rfl,⟨rfl,rfl,True.intro⟩,rfl,rfl⟩
  fresh := by
    intro b i x _ _
    simp [slot,flagged,Grid.unitTranslation]

theorem ordering (b : Unit) (j : Nat) :
    (∃ k, k < P.size ∧ P.atIdx k = j) ↔ j < 6 ∧ atlas.span b j = atlas.d b := by
  change (∃ k, k < 3 ∧ k = j) ↔ j < 6 ∧ (if j < 3 then 1 else 0 : Nat) = 1
  simp
  omega

def strip := atlas.withOrder (fun _ => P) ordering

def two (rev : Bool) : Run strip where
  b := ()
  x := 0
  seed := Grid.unitTranslation.endpoint 0
  lo := 2
  hi := 4
  order := by decide
  stop := by decide
  rev := rev

/-- Discard the first and last primitive edge. Neither endpoint of the
whole opened path has to be used by the test word. -/
def word : Word Copy := [(slot 2 true,slot 3 false),oldEdge 3 false,(slot 3 true,slot 4 false)]

theorem cropped : (two false).contains word :=
  ⟨[oldEdge 2 false],[oldEdge 4 false],rfl⟩

theorem cropped_back : (two true).contains (back word) :=
  ⟨[oldEdge 4 true],[oldEdge 2 true],rfl⟩

theorem two_returns : hits flagged word = 2 := rfl

theorem allowed (r : Bool) : (two r).permits 2 :=
  ⟨2,by change 2 < 3; decide,rfl,by change 2 ≠ 0; decide,by change zone 3 2 2 = zone 3 2 4; decide +kernel⟩

theorem word_offered : strip.offers 2 word := ⟨two false,allowed false,cropped⟩

theorem labels : strip.label (slot 2 true,slot 3 false) = 3 ∧
    strip.label (slot 3 true,slot 4 false) = 4 :=
  ⟨(two false).jump_label 0 (by decide), (two false).jump_label 1 (by decide)⟩

theorem forward_evidence : Nonempty (PhaseEvidence 6 oldOffers strip.offers matching flagged word) :=
  strip.evidence strip.covers_self 2 (by decide) word word_offered (by decide +kernel)

theorem reverse_evidence :
    Nonempty (PhaseEvidence 6 oldOffers strip.offers matching flagged (back word)) :=
  strip.evidence strip.covers_self 2 (by decide) (back word)
    ⟨two true,allowed true,cropped_back⟩ (by decide +kernel)

theorem exact_tuple :
    FixedBlockData 6 oldOffers strip.offers flagged word [oldEdge 3 false] P 3 := by
  obtain ⟨i,lim,h⟩ := (two false).fixed strip.covers_self cropped (by rw [two_returns]; decide)
  change i + 2 ≤ 2 at lim
  have : i = 0 := by omega
  subst i
  exact h

theorem reverse_tuple :
    FixedBlockData 6 oldOffers strip.offers flagged (back word) [oldEdge 3 true] P 3 := by
  obtain ⟨i,lim,h⟩ := (two true).fixed strip.covers_self cropped_back (by decide +kernel)
  change i + 2 ≤ 2 at lim
  have : i = 0 := by omega
  subst i
  exact h

/-- Excludes all other witnesses, even if they choose another run. -/
theorem only_two (i : Nat) : strip.offers i word ↔ i = 2 := by
  constructor
  · rintro ⟨R,⟨k,hk,he,drop,hz⟩,sub⟩
    change k < 3 at hk
    change k ≠ 0 at drop
    change k = i at he
    have bounds := R.all_labels sub (by rw [two_returns]; decide) (slot 3 true,slot 4 false)
      (by simp [word]) rfl
    rw [labels.2] at bounds
    have h := no_internal_cut hz 4 bounds.1 bounds.2
    change 4 % 3 ≠ k at h
    omega
  · rintro rfl
    exact word_offered

/-- Reverse the display, clip exactly at the ends of the interval [2,4]. -/
def mirror (v : Copy) : Copy := (-v.1,v.2)
def T (v : Copy) : Option Copy :=
  if 2 ≤ v.1 ∧ v.1 ≤ 4 then some (mirror v) else none
def destination : Word Copy := word.map (fun e => (mirror e.1,mirror e.2))
def newFlag : Classifier Copy := fun e => flagged (mirror e.1,mirror e.2)

theorem mirror_twice (v : Copy) : mirror (mirror v) = v := by simp [mirror]

theorem inverse {x z : Copy} (h : T x = some z) : mirror z = x := by
  unfold T at h
  split at h
  · rw [← Option.some.inj h, mirror_twice]
  · contradiction

theorem injT : PartialInjection T := fun _ _ _ h g => (inverse h).symm.trans (inverse g)

theorem preserves : FlagTransport T flagged newFlag := by
  intro a b x y hx hy
  rw [newFlag,inverse hx,inverse hy]

theorem carries_endpoint : Carries T word destination := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem transferred :
    FixedBlockData 6 oldOffers (clipOffers T strip.offers) newFlag destination [oldEdge 3 false] P 3 :=
  exact_tuple.transport injT clip_lift carries_endpoint preserves (by decide +kernel)

theorem transferred_iff (i : Nat) : clipOffers T strip.offers i destination ↔ i = 2 :=
  (clip_witness_iff injT carries_endpoint i).trans (only_two i)

/-- Right-open clipping deletes the arrival at 4. No other old word
can replace it. The equality at 4 is what decides the outcome. -/
def openT (v : Copy) : Option Copy :=
  if 2 ≤ v.1 ∧ v.1 < 4 then some (mirror v) else none

theorem deleted (i : Nat) : ¬ clipOffers openT strip.offers i destination := by
  rintro ⟨v,_,h⟩
  have ext : ∀ a b, openT a = some b → T a = some b := by
    intro a b ha
    unfold openT at ha
    split at ha
    · next h => unfold T; rw [ite_eq_left (by omega : 2 ≤ a.1 ∧ a.1 ≤ 4)]; exact ha
    · contradiction
  have mono : ∀ u u', Carries openT u u' → Carries T u u' := by
    intro u
    induction u with
    | nil => intro u' ht; cases u' <;> exact ht
    | cons a u ih =>
      intro u' ht
      cases u' with
      | nil => contradiction
      | cons b u' => exact ⟨ext _ _ ht.1,ext _ _ ht.2.1,ih _ ht.2.2⟩
  have eq := Carries.unique injT (mono _ _ h) carries_endpoint
  subst v
  have hx : none = some (mirror (slot 4 false)) := h.2.2.2.2.2.1
  contradiction

end MISR.Walk.Opened.Test
