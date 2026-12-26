module
public import Consequences
public import Example

/-!
# Endpoint transfer with target switches, and a second test with two witnesses
-/
@[expose] public section
namespace MISR.Walk.Opened.Test

theorem switches_after : Switches matching.opp destination :=
  ⟨rfl,rfl,True.intro⟩

theorem retained_2 :
    retained T matching.opp strip.offers 2 destination :=
  ⟨(transferred_iff 2).mpr rfl,switches_after⟩

theorem exact_after_clip :
    FixedBlockData 6 oldOffers (retained T matching.opp strip.offers)
      newFlag destination [oldEdge 3 false] P 3 := by
  apply exact_tuple.transport injT _ carries_endpoint preserves (by decide +kernel)
  exact clip_sub_lift (fun _ _ _ _ h => h.1)

/-- Recover an actual PhaseEvidence for the unique preimage of a
nontrivial transfer, and use its tuple with the target offers. -/
theorem certificate_after_clip :
    ∃ H : PhaseEvidence 6 oldOffers strip.offers matching flagged word,
      FixedBlockData 6 oldOffers (retained T matching.opp strip.offers)
        newFlag destination H.u H.P (Phase.low 2 H.cell) := by
  obtain ⟨v,H,hc,_,data⟩ := strip.retained_evidence strip.covers_self injT
    preserves (by decide : 2 < 6) retained_2 (by decide +kernel)
  have eq := Carries.unique injT hc carries_endpoint
  subst v
  exact ⟨H,data⟩

end MISR.Walk.Opened.Test

namespace MISR.Walk.Opened.ZeroTest
/-!
One-row primitive paths have no old links. Their two free slots are
opposite copies of the same vertex. Residue 0 omits the whole return.
Versions 1 and 2 have phases starting at different positions.
-/
abbrev Copy := Int × Bool
def M : Matching Copy where
  opp c := (c.1,!c.2)
  mate _ := none
def A : Offers Copy := fun _ v => v = []
def F : Classifier Copy := fun e =>
  (e.1.2 != e.2.2) && (if e.1.2 then e.1.1 + 1 == e.2.1 else e.2.1 + 1 == e.1.1)

def data : Atlas Int Copy Unit 5 A M F where
  grid _ := Grid.unitTranslation
  width _ := 5
  positive _ := by decide
  pin _ r x := (x,r)
  unique := by
    intro b b' r r' x y i j _ _ _ _ he
    exact ⟨Subsingleton.elim _ _,congrArg Prod.snd he,congrArg Prod.fst he⟩
  prim _ _ := []
  d _ := 0
  empty _ _ := rfl
  reverse := by intro j _ v h; rw [show v = [] from h]; rfl
  old := by
    intro b i x _ _ r
    cases r <;> exact ⟨rfl,rfl,True.intro,rfl,rfl⟩
  seen _ := ⟨0,by decide,rfl⟩
  span _ _ := 0
  first := by
    intro b i x _ _ j _
    refine ⟨⟨[],rfl,True.intro,rfl⟩,?_⟩
    intro v hv _
    rw [show v = [] from hv]
    exact Nat.le_refl _
  fresh := by
    intro b i x _ _
    simp [F,Grid.unitTranslation]

def P : Versions 5 := ⟨5,id,fun _ _ _ _ he => he,fun _ h => h⟩
def strip := data.withOrder (fun _ => P) (by
  intro b j
  change (∃ k, k < 5 ∧ k = j) ↔ j < 5 ∧ (0 : Nat) = 0
  simp)

def phase1 : Run strip := ⟨(),0,Grid.unitTranslation.endpoint 0,1,4,by decide,by decide,false⟩
def phase2 : Run strip := ⟨(),0,Grid.unitTranslation.endpoint 0,2,4,by decide,by decide,false⟩
def step (z : Int) : Copy × Copy := ((z,true),(z+1,false))
def w := [step 2,step 3]

theorem witness1 : strip.offers 1 w := by
  refine ⟨phase1,⟨1,by decide,rfl,by decide,?_⟩,[step 1],[],rfl⟩
  change zone 5 1 1 = zone 5 1 4
  decide +kernel

theorem witness2 : strip.offers 2 w := by
  refine ⟨phase2,⟨2,by decide,rfl,by decide,?_⟩,[],[],rfl⟩
  change zone 5 2 2 = zone 5 2 4
  decide +kernel

theorem common : FixedBlockData 5 A strip.offers F w [] P 3 := by
  have sub : phase1.contains w := ⟨[step 1],[],rfl⟩
  obtain ⟨i,lim,h⟩ := phase1.fixed strip.covers_self sub (by decide +kernel)
  change i + 2 ≤ 3 at lim
  have neq : i ≠ 0 := by
    intro eq
    subst i
    have bad := h.2.2.2.2.2 2 (by decide) witness2 2 (by decide +kernel) (by decide +kernel)
    exact bad rfl
  have : i = 1 := by omega
  subst i
  exact h

theorem witnesses (i : Nat) : strip.offers i w ↔ i = 1 ∨ i = 2 := by
  constructor
  · intro hw
    have hcopy := hw
    obtain ⟨_,⟨k,hk,e,hdrop,_⟩,_⟩ := hcopy
    change k < 5 at hk
    change k = i at e
    change k ≠ 0 at hdrop
    subst i
    have avoid := common.2.2.2.2.2 k hk hw
    have h3 : 3 % 5 ≠ k := avoid 3 (by decide) (by decide +kernel)
    have h4 : 4 % 5 ≠ k := avoid 4 (by decide) (by decide +kernel)
    omega
  · rintro (rfl|rfl)
    · exact witness1
    · exact witness2

theorem empty_evidence : Nonempty (PhaseEvidence 5 A strip.offers M F w) :=
  strip.evidence strip.covers_self 1 (by decide) w witness1 (by decide +kernel)

end MISR.Walk.Opened.ZeroTest
