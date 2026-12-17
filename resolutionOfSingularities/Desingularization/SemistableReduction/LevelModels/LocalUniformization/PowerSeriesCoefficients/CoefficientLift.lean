import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierBaseChange
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

def coeffsIn (A : Subalgebra vk.integer K) : Subalgebra vk.integer (MvPowerSeries σ K) where
  carrier := {F | HasCoeffsIn (A : Set K) F}
  mul_mem' := by
    classical
    intro F G hF hG d
    rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun e _ => Subalgebra.mul_mem _ (hF _) (hG _)
  add_mem' := by
    intro F G hF hG d
    rw [map_add]; exact Subalgebra.add_mem _ (hF d) (hG d)
  algebraMap_mem' := by
    classical
    intro r d
    show coeff d (algebraMap vk.integer (MvPowerSeries σ K) r) ∈ (A : Set K)
    rw [MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact A.algebraMap_mem r
    · exact A.zero_mem

def fractionSubalgebra (S : Subalgebra vk.integer (MvPowerSeries σ K)) : Subalgebra vk.integer (MvPowerSeries σ K) where
  carrier := {x | ∃ n ∈ S, ∃ d ∈ S, d ≠ 0 ∧ d * x = n}
  mul_mem' := by
    rintro x y ⟨n, hn, d, hd, hd0, e⟩ ⟨n', hn', d', hd', hd0', e'⟩
    refine ⟨n * n', S.mul_mem hn hn', d * d', S.mul_mem hd hd', mul_ne_zero hd0 hd0', ?_⟩
    rw [← e, ← e']; ring
  add_mem' := by
    rintro x y ⟨n, hn, d, hd, hd0, e⟩ ⟨n', hn', d', hd', hd0', e'⟩
    refine ⟨n * d' + d * n', S.add_mem (S.mul_mem hn hd') (S.mul_mem hd hn'), d * d', S.mul_mem hd hd',
      mul_ne_zero hd0 hd0', ?_⟩
    rw [← e, ← e']; ring
  algebraMap_mem' := by
    intro r
    exact ⟨_, S.algebraMap_mem r, 1, S.one_mem, one_ne_zero, one_mul _⟩

lemma le_fractionSubalgebra (S : Subalgebra vk.integer (MvPowerSeries σ K)) : S ≤ fractionSubalgebra S :=
  fun x hx => ⟨x, hx, 1, S.one_mem, one_ne_zero, one_mul _⟩

noncomputable def constAlgHom : K →ₐ[k] MvPowerSeries σ K := IsScalarTower.toAlgHom k K (MvPowerSeries σ K)

lemma constAlgHom_apply (f : K) : (constAlgHom (k := k) (σ := σ) f) = C f := by
  simp [constAlgHom, MvPowerSeries.algebraMap_apply]

theorem mem_fractionSubalgebra_of_adjoin_eq_top (S : Subalgebra vk.integer (MvPowerSeries σ K)) (ψ : K →ₐ[k] MvPowerSeries σ K)
    (hψ : ∀ f, f ≠ 0 → ψ f ≠ 0) (G : Set K) (hG : ∀ f ∈ G, ψ f ∈ fractionSubalgebra S)
    (htop : IntermediateField.adjoin k G = ⊤) : ∀ f, ψ f ∈ fractionSubalgebra S := by
  have hk : ∀ x : k, ψ (algebraMap k K x) ∈ fractionSubalgebra S := by
    intro x
    rw [AlgHom.commutes]
    exact exists_mul_algebraMap_eq S x
  let F : IntermediateField k K :=
    { carrier := {x | ψ x ∈ fractionSubalgebra S}
      mul_mem' := fun {a b} ha hb => by simpa only [Set.mem_ofPred_eq, map_mul] using (fractionSubalgebra S).mul_mem ha hb
      add_mem' := fun {a b} ha hb => by simpa only [Set.mem_ofPred_eq, map_add] using (fractionSubalgebra S).add_mem ha hb
      algebraMap_mem' := hk
      inv_mem' := by
        intro x hx
        by_cases hx0 : x = 0
        · show ψ x⁻¹ ∈ fractionSubalgebra S
          rw [hx0, inv_zero, map_zero]; exact (fractionSubalgebra S).zero_mem
        obtain ⟨n, hn, d, hd, hd0, e⟩ := hx
        have hn0 : n ≠ 0 := by rw [← e]; exact mul_ne_zero hd0 (hψ x hx0)
        refine ⟨d, hd, n, hn, hn0, ?_⟩
        rw [← e, mul_assoc, ← map_mul, mul_inv_cancel₀ hx0, map_one, mul_one] }
  have hle : IntermediateField.adjoin k G ≤ F := IntermediateField.adjoin_le_iff.mpr fun f hf => hG f hf
  rw [htop] at hle
  intro f
  exact hle (IntermediateField.mem_top (x := f))

end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

def liftCoeffs (A : Subalgebra vk.integer K) (F : MvPowerSeries σ K) (h : HasCoeffsIn (A : Set K) F) : MvPowerSeries σ A :=
  fun d => ⟨coeff d F, h d⟩

lemma coeff_liftCoeffs (A : Subalgebra vk.integer K) (F : MvPowerSeries σ K) (h : HasCoeffsIn (A : Set K) F) (d : σ →₀ ℕ) :
    coeff d (liftCoeffs A F h) = ⟨coeff d F, h d⟩ := rfl

lemma liftCoeffs_eq (A : Subalgebra vk.integer K) (F : MvPowerSeries σ K) (h : HasCoeffsIn (A : Set K) F) (G : MvPowerSeries σ A)
    (hG : MvPowerSeries.map A.val.toRingHom G = F) : liftCoeffs A F h = G := by
  ext d
  rw [coeff_liftCoeffs]
  show coeff d F = ((coeff d G : A) : K)
  rw [← hG, coeff_map]
  rfl

lemma map_liftCoeffs (A : Subalgebra vk.integer K) (F : MvPowerSeries σ K) (h : HasCoeffsIn (A : Set K) F) :
    MvPowerSeries.map A.val.toRingHom (liftCoeffs A F h) = F := by
  ext d
  rw [coeff_map, coeff_liftCoeffs]
  rfl

noncomputable def mapCoeffs (A : Subalgebra vk.integer K) (B : Subalgebra vk.integer (MvPowerSeries σ K)) (hB : ∀ b ∈ B, HasCoeffsIn (A : Set K) b)
    (φ : A →ₐ[vk.integer] K') : B →+* MvPowerSeries σ K' where
  toFun b := MvPowerSeries.map φ.toRingHom (liftCoeffs A b (hB _ b.2))
  map_one' := by
    rw [liftCoeffs_eq A ((1 : B) : MvPowerSeries σ K) _ 1 (by simp), map_one]
  map_mul' b c := by
    rw [liftCoeffs_eq A ((b * c : B) : MvPowerSeries σ K) _ (liftCoeffs A b (hB _ b.2) * liftCoeffs A c (hB _ c.2))
      (by rw [map_mul, map_liftCoeffs, map_liftCoeffs]; rfl), map_mul]
  map_zero' := by
    rw [liftCoeffs_eq A ((0 : B) : MvPowerSeries σ K) _ 0 (by simp), map_zero]
  map_add' b c := by
    rw [liftCoeffs_eq A ((b + c : B) : MvPowerSeries σ K) _ (liftCoeffs A b (hB _ b.2) + liftCoeffs A c (hB _ c.2))
      (by rw [RingHom.map_add, map_liftCoeffs, map_liftCoeffs]; rfl), RingHom.map_add]

lemma coeff_mapCoeffs (A : Subalgebra vk.integer K) (B : Subalgebra vk.integer (MvPowerSeries σ K)) (hB : ∀ b ∈ B, HasCoeffsIn (A : Set K) b)
    (φ : A →ₐ[vk.integer] K') (b : B) (d : σ →₀ ℕ) : coeff d (mapCoeffs A B hB φ b) = φ ⟨coeff d (b : MvPowerSeries σ K), hB _ b.2 d⟩ := by
  show coeff d (MvPowerSeries.map _ _) = _
  rw [coeff_map, coeff_liftCoeffs]
  rfl

lemma mapCoeffs_eq_map (A : Subalgebra vk.integer K) (B : Subalgebra vk.integer (MvPowerSeries σ K)) (hB : ∀ b ∈ B, HasCoeffsIn (A : Set K) b)
    (φ : A →ₐ[vk.integer] K') (b : B) (G : MvPowerSeries σ A) (hG : MvPowerSeries.map A.val.toRingHom G = b) :
    mapCoeffs A B hB φ b = MvPowerSeries.map φ.toRingHom G := by
  show MvPowerSeries.map _ (liftCoeffs A _ _) = _
  rw [liftCoeffs_eq A _ _ G hG]

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierBaseChange
