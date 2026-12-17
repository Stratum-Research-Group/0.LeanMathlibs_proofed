import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeChartOfGenerator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePointLiesOverUniquePoint
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k L : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field L] [Algebra k L]

def ringEquivOfMemIff {S T : Type*} [SetLike S L] [SubringClass S L] [SetLike T L] [SubringClass T L] (P : S) (Q : T)
    (h : ∀ x, x ∈ P ↔ x ∈ Q) : P ≃+* Q where
  toFun x := ⟨x, (h x).1 x.2⟩
  invFun x := ⟨x, (h x).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem isIntegrallyClosed_mvPolynomial_fin (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (e : ℕ) :
    IsIntegrallyClosed (MvPolynomial (Fin e) A) := by
  induction e with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toRingEquiv
  | succ e ih => haveI := ih; exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A e).symm.toRingEquiv

theorem isIntegrallyClosed_mvPolynomial (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (ι : Type) [Fintype ι] :
    IsIntegrallyClosed (MvPolynomial ι A) := by
  haveI := isIntegrallyClosed_mvPolynomial_fin A (Fintype.card ι)
  exact IsIntegrallyClosed.of_equiv (MvPolynomial.renameEquiv A (Fintype.equivFin ι)).symm.toRingEquiv

theorem mem_adjoin_iff_mem_sup (R : Subalgebra vk.integer L) {ι : Type} (a : ι → L) (x : L) :
    x ∈ Algebra.adjoin R (Set.range a) ↔ x ∈ R ⊔ Algebra.adjoin vk.integer (Set.range a) := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact (le_sup_right : _ ≤ R ⊔ _) (Algebra.subset_adjoin hx)
    | algebraMap r => exact (le_sup_left : R ≤ _) r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro hx
    refine (sup_le (fun y hy => ?_) ?_ : R ⊔ Algebra.adjoin vk.integer (Set.range a) ≤
      (Algebra.adjoin R (Set.range a)).restrictScalars vk.integer) hx
    · exact Subalgebra.algebraMap_mem _ (⟨y, hy⟩ : R)
    · refine Algebra.adjoin_le fun y hy => ?_
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
      exact Algebra.subset_adjoin (R := R) hy

theorem isIntegrallyClosed_sup_adjoin_of_algebraicIndependent (S : Subalgebra vk.integer L) [IsIntegrallyClosed S] {ι : Type} [Fintype ι] (v : ι → L)
    (hv : AlgebraicIndependent S v) : IsIntegrallyClosed (S ⊔ Algebra.adjoin vk.integer (Set.range v) : Subalgebra vk.integer L) := by
  haveI := isIntegrallyClosed_mvPolynomial S ι
  haveI : IsIntegrallyClosed (Algebra.adjoin S (Set.range v)) :=
    IsIntegrallyClosed.of_equiv hv.aevalEquiv.toRingEquiv
  exact IsIntegrallyClosed.of_equiv (ringEquivOfMemIff _ _ (mem_adjoin_iff_mem_sup S v))

theorem isIntegrallyClosed_away (hB : SpecLocalizationProperties vk) (D : Subalgebra vk.integer L) [IsIntegrallyClosed D] {m : L} (hm : m ∈ D) (hm0 : m ≠ 0) :
    IsIntegrallyClosed (away D m) := by
  have hle : D ≤ away D m := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  letI : Algebra D (away D m) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let M : Submonoid D := Submonoid.powers ⟨m, hm⟩
  have hM : M ≤ nonZeroDivisors D := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (fun h => hm0 (congrArg Subtype.val h)))
  have hinv : m⁻¹ ∈ away D m := Algebra.subset_adjoin (Or.inr rfl)
  haveI : _root_.IsLocalization M (away D m) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, @fun x y hxy => ⟨1, ?_⟩⟩
    · obtain ⟨n, hn⟩ := y.2
      refine isUnit_iff_exists_inv.2 ⟨⟨(m⁻¹) ^ n, pow_mem hinv n⟩, Subtype.ext ?_⟩
      show (((y : D) : L)) * (m⁻¹) ^ n = 1
      rw [← hn]
      simp [hm0]
    · obtain ⟨n, hn⟩ := (hB.mem_away hm hm0).1 z.2
      refine ⟨(⟨m ^ n * z, hn⟩, ⟨⟨m, hm⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      show (z : L) * (((⟨m, hm⟩ : D) ^ n : D) : L) = m ^ n * z
      simp [mul_comm]
    · have : (x : L) = y := congrArg (fun t : away D m => (t : L)) hxy
      rw [Subtype.ext this]
  exact isIntegrallyClosed_of_isLocalization (away D m) M hM

theorem mem_of_isIntegral_of_isIntegrallyClosed (A : Subalgebra vk.integer L) [IsIntegrallyClosed A]
    (hfrac : ∀ z : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b) : ∀ x : L, IsIntegral A x → x ∈ A := by
  haveI : IsFractionRing A L := IsFractionRing.of_field A L fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hz⟩
  intro x hx
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := L)).1 hx
  exact y.2

theorem normalization_eq_of_isIntegral_mem (A : Subalgebra vk.integer L) (h : ∀ x : L, IsIntegral A x → x ∈ A) : GlobalPrincipalization.normalization A = A :=
  le_antisymm (Algebra.adjoin_le fun x hx => h x hx) (le_normalization A)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePointLiesOverUniquePoint
