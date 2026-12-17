import Desingularization.SemistableReduction.LevelSubgroups.InvariantRingHom
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j) (E : Subgroup (U.AA ≃+* U.AA))

def invariantSubring : Subring P where
  carrier := {y | ∃ h : y ∈ U.AA, ∀ δ ∈ E, δ ⟨y, h⟩ = ⟨y, h⟩}
  mul_mem' {a b} ha hb := ⟨U.AA.mul_mem ha.1 hb.1, fun δ hδ => by
    obtain ⟨ha', ha⟩ := ha; obtain ⟨hb', hb⟩ := hb
    have e : (⟨a * b, U.AA.mul_mem ha' hb'⟩ : U.AA) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
    rw [e, map_mul, ha δ hδ, hb δ hδ]⟩
  one_mem' := ⟨U.AA.one_mem, fun δ _ => map_one δ⟩
  add_mem' {a b} ha hb := ⟨U.AA.add_mem ha.1 hb.1, fun δ hδ => by
    obtain ⟨ha', ha⟩ := ha; obtain ⟨hb', hb⟩ := hb
    have e : (⟨a + b, U.AA.add_mem ha' hb'⟩ : U.AA) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
    rw [e, map_add, ha δ hδ, hb δ hδ]⟩
  zero_mem' := ⟨U.AA.zero_mem, fun δ _ => map_zero δ⟩
  neg_mem' {a} ha := ⟨U.AA.neg_mem ha.1, fun δ hδ => by
    obtain ⟨ha', ha⟩ := ha
    have e : (⟨-a, U.AA.neg_mem ha'⟩ : U.AA) = -⟨a, ha'⟩ := rfl
    rw [e, map_neg, ha δ hδ]⟩

lemma mem_invariantSubring_iff (y : U.AA) : (y : P) ∈ invariantSubring U E ↔ ∀ δ ∈ E, δ y = y :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨y.2, h⟩⟩

lemma invariantSubring_le_affinoidRing : invariantSubring U E ≤ U.AA := fun _ h => h.1

variable (hE : (E : Set (U.AA ≃+* U.AA)).Finite) (hiso : ∀ δ ∈ E, IsIsometry U δ)
include hiso

lemma isClosed_invariantSubring : IsClosed (invariantSubring U E : Set P) := by
  have hc : ∀ δ ∈ E, Continuous (δ : U.AA → U.AA) := fun δ hδ =>
    (AddMonoidHomClass.isometry_of_norm δ (fun y => hiso δ hδ y)).continuous
  have hS : IsClosed {y : U.AA | ∀ δ ∈ E, δ y = y} := by
    have : {y : U.AA | ∀ δ ∈ E, δ y = y} = ⋂ δ ∈ E, {y | δ y = y} := by ext; simp
    rw [this]
    exact isClosed_biInter fun δ hδ => isClosed_eq (hc δ hδ) continuous_id
  have e : (invariantSubring U E : Set P) = Subtype.val '' {y : U.AA | ∀ δ ∈ E, δ y = y} := by
    ext y
    constructor
    · rintro ⟨h, hy⟩; exact ⟨⟨y, h⟩, hy, rfl⟩
    · rintro ⟨y', hy', rfl⟩; exact (mem_invariantSubring_iff U E y').2 hy'
  rw [e]
  exact U.aff.2.1.isClosedEmbedding_subtypeVal.isClosedMap _ hS

def orbitCharpoly (y : unitBall U) : Polynomial (unitBall U) :=
  @Finset.prod _ _ _ (@Finset.univ E hE.fintype) fun δ => Polynomial.X - Polynomial.C (unitBallMap U δ (hiso δ δ.2) y)

lemma orbitCharpoly_monic (y : unitBall U) : (orbitCharpoly U E hE hiso y).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

lemma orbitCharpoly_eval_self (y : unitBall U) : (orbitCharpoly U E hE hiso y).eval y = 0 := by
  letI := hE.fintype
  rw [orbitCharpoly, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (1 : E))
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  rfl

lemma orbitCharpoly_map_unitBallMap {ε : U.AA ≃+* U.AA} (hε : ε ∈ E) (y : unitBall U) :
    (orbitCharpoly U E hE hiso y).map (unitBallMap U ε (hiso ε hε)) = orbitCharpoly U E hE hiso y := by
  letI := hE.fintype
  simp only [orbitCharpoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  refine Fintype.prod_equiv (Equiv.mulLeft (⟨ε, hε⟩ : E)) _ _ fun δ => ?_
  congr 2

lemma unitBallMap_orbitCharpoly_coeff {ε : U.AA ≃+* U.AA} (hε : ε ∈ E) (y : unitBall U) (i : ℕ) :
    unitBallMap U ε (hiso ε hε) ((orbitCharpoly U E hE hiso y).coeff i) = (orbitCharpoly U E hE hiso y).coeff i := by
  rw [← Polynomial.coeff_map, orbitCharpoly_map_unitBallMap]

lemma orbitCharpoly_coeff_mem_invariantSubring (y : unitBall U) (i : ℕ) : (((orbitCharpoly U E hE hiso y).coeff i : unitBall U) : P) ∈ invariantSubring U E := by
  refine ⟨((orbitCharpoly U E hE hiso y).coeff i).2.1, fun ε hε => ?_⟩
  have := congrArg Subtype.val (unitBallMap_orbitCharpoly_coeff U E hE hiso hε y i)
  exact Subtype.ext this

end

end Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
end
