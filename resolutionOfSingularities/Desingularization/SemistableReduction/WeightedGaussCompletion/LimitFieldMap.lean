import Desingularization.SemistableReduction.WeightedGaussCompletion.AnisotropicNormBound
import Desingularization.SemistableReduction.AdditivePolynomials.InitialReductions
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis

lemma matrix_ext_of_evalRingHom {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)] {Rg : Subring (∀ n, H n)} {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) Rg} (h : ∀ n, A.map (evalRingHom Rg n) = B.map (evalRingHom Rg n)) : A = B := by
  funext a l
  exact ext_of_evalRingHom_eq fun n => congrFun (congrFun (h n) a) l

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {H' : ℕ → Type u} [∀ n, NormedField (H' n)] [∀ n, IsUltrametricDist (H' n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {K : Type u} [NormedField K] [IsUltrametricDist K] {Rg : Subring (∀ n, H n)} {π : Rg →+* K}
  {K' : Type u} [NormedField K'] [IsUltrametricDist K'] {Rg' : Subring (∀ n, H' n)}
  {π' : Rg' →+* K'}

def componentwiseMap (hc : IsGrowthUltralimit H t U K Rg π) (hc' : IsGrowthUltralimit H' t U K' Rg' π') (ι : ∀ n, H n →+* H' n)
    (hι : ∀ n x, ‖ι n x‖ = ‖x‖) : Rg →+* Rg' :=
  (RingHom.pi fun n => (ι n).comp (evalRingHom Rg n)).codRestrict Rg' fun x => by
    obtain ⟨C, hC⟩ := (hc.mem (x : ∀ n, H n)).1 x.2
    exact (hc'.mem _).2 ⟨C, fun n => by
      show ‖ι n (evalRingHom Rg n x)‖ ≤ _
      rw [hι]; exact hC n⟩

lemma evalRingHom_componentwiseMap (hc : IsGrowthUltralimit H t U K Rg π) (hc' : IsGrowthUltralimit H' t U K' Rg' π') (ι : ∀ n, H n →+* H' n)
    (hι : ∀ n x, ‖ι n x‖ = ‖x‖) (x : Rg) (n : ℕ) :
    evalRingHom Rg' n (componentwiseMap hc hc' ι hι x) = ι n (evalRingHom Rg n x) := rfl

lemma norm_componentwiseMap (hc : IsGrowthUltralimit H t U K Rg π) (hc' : IsGrowthUltralimit H' t U K' Rg' π') (ι : ∀ n, H n →+* H' n)
    (hι : ∀ n x, ‖ι n x‖ = ‖x‖) (x : Rg) : ‖π' (componentwiseMap hc hc' ι hι x)‖ = ‖π x‖ := by
  refine tendsto_nhds_unique (hc'.lim (componentwiseMap hc hc' ι hι x)) ?_
  have := hc.lim x
  refine this.congr fun n => ?_
  show ‖(x : ∀ n, H n) n‖ ^ (1 / t n) = ‖ι n (evalRingHom Rg n x)‖ ^ (1 / t n)
  rw [hι]; rfl

noncomputable def limitFieldMap (hc : IsGrowthUltralimit H t U K Rg π) (hc' : IsGrowthUltralimit H' t U K' Rg' π')
    (ι : ∀ n, H n →+* H' n) (hι : ∀ n x, ‖ι n x‖ = ‖x‖) : K →+* K' :=
  (π.liftOfSurjective hc.surj) ⟨π'.comp (componentwiseMap hc hc' ι hι), fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢
    rw [RingHom.comp_apply, ← norm_eq_zero, norm_componentwiseMap, hx, norm_zero]⟩

lemma limitFieldMap_map_eq_componentwiseMap (hc : IsGrowthUltralimit H t U K Rg π) (hc' : IsGrowthUltralimit H' t U K' Rg' π')
    (ι : ∀ n, H n →+* H' n) (hι : ∀ n x, ‖ι n x‖ = ‖x‖) (x : Rg) :
    limitFieldMap hc hc' ι hι (π x) = π' (componentwiseMap hc hc' ι hι x) :=
  RingHom.liftOfSurjective_comp_apply _ hc.surj _ x

variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma residueFieldLift_eq_of_eqOn_subfield (hc : IsGrowthUltralimit H t U K Rg π) (K1 : Subfield E)
    (himm : ∀ x : E, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (T₁ T₂ : ∀ n, E →+* H n)
    (hT₁ : ∀ n x, ‖T₁ n x‖ = ‖x‖) (hT₂ : ∀ n x, ‖T₂ n x‖ = ‖x‖)
    (hag : ∀ n, ∀ x ∈ K1, T₁ n x = T₂ n x) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField E) :
    residueFieldLift hc T₁ hT₁ k = residueFieldLift hc T₂ hT₂ k := by
  rw [← residue_residueLift K1 himm k, residueFieldLift_residue, residueFieldLift_residue]
  congr 1
  exact ext_of_evalRingHom_eq fun n => hag n _ (residueLift_mem K1 himm k)

lemma residueFieldLift_eq_residueLift (hc : IsGrowthUltralimit H t U K Rg π) (K1 : Subfield E)
    (himm : ∀ x : E, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (T : ∀ n, E →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField E) :
    residueFieldLift hc T hT k = π (valuationRingToSubring hc T hT (residueLift K1 himm k)) := by
  conv_lhs => rw [← residue_residueLift K1 himm k]
  rfl

end

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {K : Type u} [NormedField K] [IsUltrametricDist K] {Rg : Subring (ℕ → M)} {π : Rg →+* K}

def subfieldSequences (Rg : Subring (ℕ → M)) : Subring Rg where
  carrier := {x | ∀ n, (x : ℕ → M) n ∈ K1}
  mul_mem' hx hy n := K1.mul_mem (hx n) (hy n)
  one_mem' n := K1.one_mem
  add_mem' hx hy n := K1.add_mem (hx n) (hy n)
  zero_mem' n := K1.zero_mem
  neg_mem' hx n := K1.neg_mem (hx n)

def limitSubring (Rg : Subring (ℕ → M)) (π : Rg →+* K) : Subring K := (subfieldSequences K1 Rg).map π

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {K' : Type u} [NormedField K'] [IsUltrametricDist K'] {Rg' : Subring (∀ n, H n)}
  {π' : Rg' →+* K'}

lemma limitFieldMap_eq_of_eqOn_subfield (hc : IsGrowthUltralimit (fun _ => M) t U K Rg π) (hc' : IsGrowthUltralimit H t U K' Rg' π')
    (ι₁ ι₂ : ∀ n, M →+* H n) (hι₁ : ∀ n x, ‖ι₁ n x‖ = ‖x‖) (hι₂ : ∀ n x, ‖ι₂ n x‖ = ‖x‖)
    (hag : ∀ n, ∀ x ∈ K1, ι₁ n x = ι₂ n x) {y : K} (hy : y ∈ limitSubring K1 Rg π) :
    limitFieldMap hc hc' ι₁ hι₁ y = limitFieldMap hc hc' ι₂ hι₂ y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [limitFieldMap_map_eq_componentwiseMap, limitFieldMap_map_eq_componentwiseMap]
  congr 1
  exact ext_of_evalRingHom_eq fun n => hag n _ (hx n)

lemma residueFieldLift_mem_limitSubring (hc : IsGrowthUltralimit (fun _ => M) t U K Rg π)
    (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) :
    residueFieldLift hc (fun _ => RingHom.id M) (fun _ _ => rfl) k ∈ limitSubring K1 Rg π := by
  rw [residueFieldLift_eq_residueLift hc K1 himm]
  exact ⟨_, fun n => residueLift_mem K1 himm k, rfl⟩

end

section
variable {σ : Type*}
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖)

noncomputable def evalLift {Ω : Type u} [Field Ω] (ι : M →+* Ω) (f : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField M))
    (y : σ → Ω) : Ω :=
  ∑ d ∈ f.support, ι (residueLift K1 himm (f.coeff d)) * ∏ i ∈ d.support, y i ^ d i

lemma norm_evalLift_le_one {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (ι : M →+* Ω)
    (hι : ∀ x, ‖ι x‖ = ‖x‖) (f : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (y : σ → Ω) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ‖evalLift K1 himm ι f y‖ ≤ 1 := by
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun d _ => ?_
  rw [norm_mul, hι, norm_prod]
  refine mul_le_one₀ (norm_residueLift_le_one K1 himm _) (Finset.prod_nonneg fun i _ => norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy i)

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {K : Type u} [NormedField K] [IsUltrametricDist K] {Rg : Subring (∀ n, H n)} {π : Rg →+* K}

noncomputable def evalLiftSequences (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, M →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (f : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (y : σ → Rg) : Rg :=
  ∑ d ∈ f.support, valuationRingToSubring hc T hT (residueLift K1 himm (f.coeff d)) * ∏ i ∈ d.support, y i ^ d i

lemma evalRingHom_evalLiftSequences (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, M →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (f : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (y : σ → Rg) (n : ℕ) :
    evalRingHom Rg n (evalLiftSequences K1 himm hc T hT f y) = evalLift K1 himm (T n) f (fun i => evalRingHom Rg n (y i)) := by
  simp only [evalLiftSequences, evalLift, map_sum, map_mul, map_prod, map_pow]
  rfl

lemma eval₂_residueFieldLift_eq_evalLiftSequences (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, M →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (f : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (y : σ → Rg) :
    eval₂ (residueFieldLift hc T hT) (fun i => π (y i)) f = π (evalLiftSequences K1 himm hc T hT f y) := by
  rw [MvPolynomial.eval₂_eq, evalLiftSequences, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod, residueFieldLift_eq_residueLift hc K1 himm]
  simp only [map_pow]

end
end Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
