import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NormOfAlgebraMap
noncomputable section
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] {η : SeminormPoint vk K} {P : K →ₐ[k] Ω}

theorem valuation_le_one_of_mem_groundValuationRing (hP : IsIsometricEmbedding η P) (c : groundValuationRing k (normValuation Ω)) : vk (c : k) ≤ 1 := by
  have h1 : normValuation Ω (algebraMap k Ω (c : k)) ≤ 1 := c.2
  change ‖algebraMap k Ω (c : k)‖₊ ≤ 1 at h1
  have h2 : ‖algebraMap k Ω (c : k)‖ ≤ 1 := by exact_mod_cast h1
  rw [IsIsometricEmbedding.norm_algebraMap hP] at h2
  exact_mod_cast h2

theorem mem_groundValuationRing_of_le_one (hP : IsIsometricEmbedding η P) {c : k} (hc : vk c ≤ 1) : c ∈ groundValuationRing k (normValuation Ω) := by
  show normValuation Ω (algebraMap k Ω c) ≤ 1
  change ‖algebraMap k Ω c‖₊ ≤ 1
  have h : ‖algebraMap k Ω c‖ ≤ 1 := by rw [IsIsometricEmbedding.norm_algebraMap hP]; exact_mod_cast hc
  exact_mod_cast h

def imageSubalgebra (hP : IsIsometricEmbedding η P) (A : Subalgebra vk.integer K) : Subalgebra (groundValuationRing k (normValuation Ω)) Ω where
  carrier := P '' (A : Set K)
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, A.mul_mem ha hb, map_mul P a b⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, A.add_mem ha hb, map_add P a b⟩
  algebraMap_mem' c := ⟨algebraMap k K (c : k),
    A.algebraMap_mem (⟨(c : k), (Valuation.mem_integer_iff _ _).2 (valuation_le_one_of_mem_groundValuationRing hP c)⟩ : vk.integer), P.commutes _⟩

theorem coe_imageSubalgebra (hP : IsIsometricEmbedding η P) (A : Subalgebra vk.integer K) : (imageSubalgebra hP A : Set Ω) = P '' (A : Set K) := rfl

theorem adjoin_image_eq_imageSubalgebra (hP : IsIsometricEmbedding η P) (A : Subalgebra vk.integer K) :
    Algebra.adjoin (groundValuationRing k (normValuation Ω)) (P '' (A : Set K)) = imageSubalgebra hP A :=
  le_antisymm (Algebra.adjoin_le fun _ hy => hy) fun _ hz => Algebra.subset_adjoin hz

theorem imageSubalgebra_adjoin (hP : IsIsometricEmbedding η P) (S : Set K) :
    imageSubalgebra hP (Algebra.adjoin vk.integer S) = Algebra.adjoin (groundValuationRing k (normValuation Ω)) (P '' S) := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r =>
      have h : P (algebraMap vk.integer K r) = algebraMap (groundValuationRing k (normValuation Ω)) Ω ⟨(r : k), mem_groundValuationRing_of_le_one hP ((Valuation.mem_integer_iff _ _).1 r.2)⟩ :=
        P.commutes (r : k)
      rw [h]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  · exact Algebra.adjoin_le fun _ ⟨a, ha, h⟩ => ⟨a, Algebra.subset_adjoin ha, h⟩

theorem fg_imageSubalgebra (hP : IsIsometricEmbedding η P) {A : Subalgebra vk.integer K} (hA : A.FG) : (imageSubalgebra hP A).FG := by
  classical
  obtain ⟨S, rfl⟩ := hA
  refine ⟨S.image P, ?_⟩
  rw [Finset.coe_image, imageSubalgebra_adjoin hP]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra
