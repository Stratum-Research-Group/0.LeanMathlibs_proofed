import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.AnisotropicNormBound
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.UltrametricReductionBound
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension

lemma residueMatrix_ext {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)] {Rg : Subring (∀ n, H n)} {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) Rg} (h : ∀ n, A.map (evaluation Rg n) = B.map (evaluation Rg n)) : A = B := by
  funext a l
  exact ext_ring fun n => congrFun (congrFun (h n) a) l

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {H' : ℕ → Type u} [∀ n, NormedField (H' n)] [∀ n, IsUltrametricDist (H' n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {K : Type u} [NormedField K] [IsUltrametricDist K] {Rg : Subring (∀ n, H n)} {π : Rg →+* K}
  {K' : Type u} [NormedField K'] [IsUltrametricDist K'] {Rg' : Subring (∀ n, H' n)}
  {π' : Rg' →+* K'}

def backwardMap (hc : CauchyData H t U K Rg π) (hc' : CauchyData H' t U K' Rg' π') (ι : ∀ n, H n →+* H' n)
    (hι : ∀ n x, ‖ι n x‖ = ‖x‖) : Rg →+* Rg' :=
  (RingHom.pi fun n => (ι n).comp (evaluation Rg n)).codRestrict Rg' fun x => by
    obtain ⟨C, hC⟩ := (hc.mem (x : ∀ n, H n)).1 x.2
    exact (hc'.mem _).2 ⟨C, fun n => by
      show ‖ι n (evaluation Rg n x)‖ ≤ _
      rw [hι]; exact hC n⟩

lemma residueEval_psi (hc : CauchyData H t U K Rg π) (hc' : CauchyData H' t U K' Rg' π') (ι : ∀ n, H n →+* H' n)
    (hι : ∀ n x, ‖ι n x‖ = ‖x‖) (x : Rg) (n : ℕ) :
    evaluation Rg' n (backwardMap hc hc' ι hι x) = ι n (evaluation Rg n x) := rfl

lemma norm_inverseMap (hc : CauchyData H t U K Rg π) (hc' : CauchyData H' t U K' Rg' π') (ι : ∀ n, H n →+* H' n)
    (hι : ∀ n x, ‖ι n x‖ = ‖x‖) (x : Rg) : ‖π' (backwardMap hc hc' ι hι x)‖ = ‖π x‖ := by
  refine tendsto_nhds_unique (hc'.lim (backwardMap hc hc' ι hι x)) ?_
  have := hc.lim x
  refine this.congr fun n => ?_
  show ‖(x : ∀ n, H n) n‖ ^ (1 / t n) = ‖ι n (evaluation Rg n x)‖ ^ (1 / t n)
  rw [hι]; rfl

noncomputable def inclusionMap (hc : CauchyData H t U K Rg π) (hc' : CauchyData H' t U K' Rg' π')
    (ι : ∀ n, H n →+* H' n) (hι : ∀ n x, ‖ι n x‖ = ‖x‖) : K →+* K' :=
  (π.liftOfSurjective hc.surj) ⟨π'.comp (backwardMap hc hc' ι hι), fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢
    rw [RingHom.comp_apply, ← norm_eq_zero, norm_inverseMap, hx, norm_zero]⟩

lemma comparisonMap_uniformizer (hc : CauchyData H t U K Rg π) (hc' : CauchyData H' t U K' Rg' π')
    (ι : ∀ n, H n →+* H' n) (hι : ∀ n x, ‖ι n x‖ = ‖x‖) (x : Rg) :
    inclusionMap hc hc' ι hι (π x) = π' (backwardMap hc hc' ι hι x) :=
  RingHom.liftOfSurjective_comp_apply _ hc.surj _ x

variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma liftHom_eq_of_agree (hc : CauchyData H t U K Rg π) (K1 : Subfield E)
    (himm : ∀ x : E, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (T₁ T₂ : ∀ n, E →+* H n)
    (hT₁ : ∀ n x, ‖T₁ n x‖ = ‖x‖) (hT₂ : ∀ n x, ‖T₂ n x‖ = ‖x‖)
    (hag : ∀ n, ∀ x ∈ K1, T₁ n x = T₂ n x) (k : residue E) :
    forwardMap hc T₁ hT₁ k = forwardMap hc T₂ hT₂ k := by
  rw [← residue_lift K1 himm k, residue_reductionMap, residue_reductionMap]
  congr 1
  exact ext_ring fun n => hag n _ (lift_mem K1 himm k)

lemma liftHom_eq_lift (hc : CauchyData H t U K Rg π) (K1 : Subfield E)
    (himm : ∀ x : E, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (T : ∀ n, E →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (k : residue E) :
    forwardMap hc T hT k = π (Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension.backwardMap hc T hT (liftMap K1 himm k)) := by
  conv_lhs => rw [← residue_lift K1 himm k]
  rfl

end

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {K : Type u} [NormedField K] [IsUltrametricDist K] {Rg : Subring (ℕ → M)} {π : Rg →+* K}

def remainder (Rg : Subring (ℕ → M)) : Subring Rg where
  carrier := {x | ∀ n, (x : ℕ → M) n ∈ K1}
  mul_mem' hx hy n := K1.mul_mem (hx n) (hy n)
  one_mem' n := K1.one_mem
  add_mem' hx hy n := K1.add_mem (hx n) (hy n)
  zero_mem' n := K1.zero_mem
  neg_mem' hx n := K1.neg_mem (hx n)

def coefficientMap (Rg : Subring (ℕ → M)) (π : Rg →+* K) : Subring K := (remainder K1 Rg).map π

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {K' : Type u} [NormedField K'] [IsUltrametricDist K'] {Rg' : Subring (∀ n, H n)}
  {π' : Rg' →+* K'}

lemma comparisonMap_agree (hc : CauchyData (fun _ => M) t U K Rg π) (hc' : CauchyData H t U K' Rg' π')
    (ι₁ ι₂ : ∀ n, M →+* H n) (hι₁ : ∀ n x, ‖ι₁ n x‖ = ‖x‖) (hι₂ : ∀ n x, ‖ι₂ n x‖ = ‖x‖)
    (hag : ∀ n, ∀ x ∈ K1, ι₁ n x = ι₂ n x) {y : K} (hy : y ∈ coefficientMap K1 Rg π) :
    inclusionMap hc hc' ι₁ hι₁ y = inclusionMap hc hc' ι₂ hι₂ y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [comparisonMap_uniformizer, comparisonMap_uniformizer]
  congr 1
  exact ext_ring fun n => hag n _ (hx n)

lemma liftHom_mem_unitBall (hc : CauchyData (fun _ => M) t U K Rg π)
    (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : residue M) :
    forwardMap hc (fun _ => RingHom.id M) (fun _ _ => rfl) k ∈ coefficientMap K1 Rg π := by
  rw [liftHom_eq_lift hc K1 himm]
  exact ⟨_, fun n => lift_mem K1 himm k, rfl⟩

end

section
variable {σ : Type*}
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖)

noncomputable def leftEvaluation {Ω : Type u} [Field Ω] (ι : M →+* Ω) (f : MvPolynomial σ (residue M))
    (y : σ → Ω) : Ω :=
  ∑ d ∈ f.support, ι (liftMap K1 himm (f.coeff d)) * ∏ i ∈ d.support, y i ^ d i

lemma norm_liftEval_le {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (ι : M →+* Ω)
    (hι : ∀ x, ‖ι x‖ = ‖x‖) (f : MvPolynomial σ (residue M)) (y : σ → Ω) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ‖leftEvaluation K1 himm ι f y‖ ≤ 1 := by
  refine norm_sum_le_sup _ _ zero_le_one fun d _ => ?_
  rw [norm_mul, hι, norm_prod]
  refine mul_le_one₀ (norm_lift K1 himm _) (Finset.prod_nonneg fun i _ => norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy i)

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {K : Type u} [NormedField K] [IsUltrametricDist K] {Rg : Subring (∀ n, H n)} {π : Rg →+* K}

noncomputable def twoSidedEvaluation (hc : CauchyData H t U K Rg π) (T : ∀ n, M →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (f : MvPolynomial σ (residue M)) (y : σ → Rg) : Rg :=
  ∑ d ∈ f.support, Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension.backwardMap hc T hT (liftMap K1 himm (f.coeff d)) * ∏ i ∈ d.support, y i ^ d i

lemma residueEval_liftEval (hc : CauchyData H t U K Rg π) (T : ∀ n, M →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (f : MvPolynomial σ (residue M)) (y : σ → Rg) (n : ℕ) :
    evaluation Rg n (twoSidedEvaluation K1 himm hc T hT f y) = leftEvaluation K1 himm (T n) f (fun i => evaluation Rg n (y i)) := by
  simp only [twoSidedEvaluation, leftEvaluation, map_sum, map_mul, map_prod, map_pow]
  rfl

lemma eval₂_liftEval (hc : CauchyData H t U K Rg π) (T : ∀ n, M →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (f : MvPolynomial σ (residue M)) (y : σ → Rg) :
    eval₂ (forwardMap hc T hT) (fun i => π (y i)) f = π (twoSidedEvaluation K1 himm hc T hT f y) := by
  rw [MvPolynomial.eval₂_eq, twoSidedEvaluation, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod, liftHom_eq_lift hc K1 himm]
  simp only [map_pow]

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
