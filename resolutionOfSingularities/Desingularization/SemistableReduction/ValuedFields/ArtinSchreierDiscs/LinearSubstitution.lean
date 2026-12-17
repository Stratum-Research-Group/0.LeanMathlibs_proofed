import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FlowData
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.IntegralCoeffs
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InfiniteResidueField
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.LinearSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {R : Type u} [CommRing R] {α β γ : Type}

lemma finsum_eq_sum_range_of_support_subset {M : Type*} [AddCommMonoid M] {f : β → M} {g : α → β}
    (hg : Function.Injective g) (h : Function.support f ⊆ Set.range g) :
    ∑ᶠ i, f i = ∑ᶠ j, f (g j) := by
  rw [← finsum_mem_range hg, finsum_mem_def, Set.indicator_eq_self.2 h]

lemma subst_reindex [Finite α] [Finite β] (g : α → β) (hg : Function.Injective g)
    {τ : β → MvPowerSeries γ R} (hτ : ∀ i, constantCoeff (τ i) = 0)
    (F : MvPowerSeries β R) (G : MvPowerSeries α R)
    (hG : ∀ I, coeff I G = coeff (Finsupp.mapDomain g I) F)
    (hF : ∀ K, coeff K F ≠ 0 → ↑K.support ⊆ Set.range g) :
    subst τ F = subst (τ ∘ g) G := by
  classical
  have h1 : HasSubst τ := hasSubst_of_constantCoeff_zero hτ
  have h2 : HasSubst (τ ∘ g) := hasSubst_of_constantCoeff_zero fun i => hτ (g i)
  ext e
  rw [coeff_subst h1, coeff_subst h2]
  have key : ∀ I : α →₀ ℕ, coeff I G • coeff e (I.prod fun s k => (τ ∘ g) s ^ k) =
      coeff (Finsupp.mapDomain g I) F •
        coeff e ((Finsupp.mapDomain g I).prod fun s k => τ s ^ k) := by
    intro I
    rw [hG, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    rfl
  simp_rw [key]
  refine finsum_eq_sum_range_of_support_subset
    (f := fun K => coeff K F • coeff e (K.prod fun s k => τ s ^ k)) (Finsupp.mapDomain_injective hg) ?_
  intro K hK
  have hK' : coeff K F ≠ 0 := fun h0 => hK (by simp [h0])
  exact ⟨_, Finsupp.mapDomain_comapDomain g hg K (hF K hK')⟩

lemma constantCoeff_subst_of_constantCoeff_zero [Finite α] {a : α → MvPowerSeries γ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries α R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have h0 : constantCoeff (subst a (f - C (constantCoeff f))) = 0 :=
    constantCoeff_subst_eq_zero hs ha (by simp)
  have e : subst a (f - C (constantCoeff f)) = subst a f - C (constantCoeff f) := by
    rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom, subst_C]
  rw [e, map_sub, constantCoeff_C, sub_eq_zero] at h0
  exact h0

end

section
variable {E : Type u} [NormedField E] {α : Type}

noncomputable def linearForm (c : α → E) : α → PowerSeries E := fun l => PowerSeries.C (c l) * PowerSeries.X

lemma linearSubst_C (c : α → E) (l : α) : constantCoeff (linearForm c l) = 0 := by
  simp only [linearForm, map_mul]
  rw [show (PowerSeries.X : PowerSeries E) = MvPowerSeries.X () from rfl, constantCoeff_X, mul_zero]

lemma exists_totalDegree_le [Finite α] (N : ℕ) : {I : α →₀ ℕ | I.degree = N}.Finite := by
  classical
  have : Fintype α := Fintype.ofFinite α
  apply (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : α => N)).subset
  intro I hI
  rw [Set.mem_Iic, Finsupp.le_def]; intro m
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  exact (Finsupp.le_degree m I).trans (le_of_eq hI)

lemma linearSubst_prod (c : α → E) (I : α →₀ ℕ) :
    (I.prod fun l k => linearForm c l ^ k) =
      PowerSeries.C (I.prod fun l k => c l ^ k) * PowerSeries.X ^ I.degree := by
  simp only [linearForm, mul_pow]
  rw [Finsupp.prod_mul, map_finsuppProd]
  congr 1
  · simp [Finsupp.prod]
  · rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
    rfl

lemma coeff_linearSubst [Finite α] (c : α → E) (g : MvPowerSeries α E) (e : ℕ) :
    PowerSeries.coeff e (subst (linearForm c) g : PowerSeries E) =
      ∑ᶠ I, coeff I g * (if I.degree = e then I.prod (fun l k => c l ^ k) else 0) := by
  have hs : HasSubst (linearForm c) := hasSubst_of_constantCoeff_zero (linearSubst_C c)
  rw [PowerSeries.coeff_def (s := Finsupp.single () e) (by simp), coeff_subst hs]
  refine finsum_congr fun I => ?_
  rw [smul_eq_mul, linearSubst_prod, ← PowerSeries.coeff_def (s := Finsupp.single () e) (n := e) (by simp),
    PowerSeries.coeff_C_mul_X_pow]
  congr 1
  exact if_congr eq_comm rfl rfl

lemma support_linearSubst_sub [Finite α] (c : α → E) (g : MvPowerSeries α E) (e : ℕ) :
    Function.support (fun I : α →₀ ℕ =>
        coeff I g * (if I.degree = e then I.prod (fun l k => c l ^ k) else 0)) ⊆
      ↑(exists_totalDegree_le (α := α) e).toFinset := by
  intro I hI
  by_cases h : I.degree = e
  · simpa using h
  · exact absurd (by simp [h]) hI

lemma norm_prod_le [IsUltrametricDist E] (c : α → E) {r : ℝ} (hr : 0 ≤ r) (hc : ∀ l, ‖c l‖ ≤ r)
    (I : α →₀ ℕ) : ‖I.prod (fun l k => c l ^ k)‖ ≤ r ^ I.degree := by
  rw [Finsupp.prod, norm_prod]
  calc ∏ l ∈ I.support, ‖c l ^ I l‖ ≤ ∏ l ∈ I.support, r ^ I l :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hc l) _
    _ = r ^ I.degree := by rw [Finset.prod_pow_eq_pow_sum]; rfl

lemma norm_coeff_linearSubst_le [IsUltrametricDist E] [Finite α] (c : α → E) {r B : ℝ} (hr : 0 ≤ r)
    (hB : 0 ≤ B) (hc : ∀ l, ‖c l‖ ≤ r) (g : MvPowerSeries α E) (hg : ∀ I, ‖coeff I g‖ ≤ B) (e : ℕ) :
    ‖PowerSeries.coeff e (subst (linearForm c) g : PowerSeries E)‖ ≤ B * r ^ e := by
  classical
  rw [coeff_linearSubst, finsum_eq_sum_of_support_subset _ (support_linearSubst_sub c g e)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
  rw [norm_mul]
  split_ifs with h
  · rw [← h]
    exact mul_le_mul (hg I) (norm_prod_le c hr hc I) (norm_nonneg _) hB
  · simp; positivity

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {α : Type} [Fintype α]

lemma prod_smul_pow (π : E) (z : α → E) (I : α →₀ ℕ) :
    I.prod (fun l k => (π * z l) ^ k) = π ^ I.degree * I.prod (fun l k => z l ^ k) := by
  simp only [mul_pow]
  rw [Finsupp.prod_mul]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl

lemma exists_line [Infinite (IsLocalRing.ResidueField (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.stalk E))]
    (f : MvPowerSeries α E) (I₀ : α →₀ ℕ) (π : E) :
    ∃ z : α → E, (∀ l, ‖z l‖ ≤ 1) ∧ ‖π‖ ^ I₀.degree * ‖coeff I₀ f‖ ≤
      ‖PowerSeries.coeff I₀.degree (subst (linearForm fun l => π * z l) f : PowerSeries E)‖ := by
  classical
  set d := I₀.degree with hd
  set D := (exists_totalDegree_le (α := α) d).toFinset with hD
  have memD : ∀ I, I ∈ D ↔ I.degree = d := fun I => by simp [D]
  have hI₀D : I₀ ∈ D := (memD I₀).2 rfl
  obtain ⟨Is, hIsD, hmax⟩ := D.exists_max_image (fun I => ‖coeff I f‖) ⟨I₀, hI₀D⟩
  by_cases h0 : coeff Is f = 0
  · have : coeff I₀ f = 0 := norm_eq_zero.1
      (le_antisymm (by simpa [h0] using hmax I₀ hI₀D) (norm_nonneg _))
    exact ⟨0, by simp, by simp [this]⟩
  let Q : MvPolynomial α E := ∑ I ∈ D, MvPolynomial.monomial I (coeff I f / coeff Is f)
  have hQ : ∀ I, Q.coeff I = if I ∈ D then coeff I f / coeff Is f else 0 := by
    intro I
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hQ1 : ∀ I, ‖Q.coeff I‖ ≤ 1 := by
    intro I; rw [hQ]; split_ifs with h
    · rw [norm_div, div_le_one (norm_pos_iff.2 h0)]; exact hmax I h
    · simp
  have hQs : ‖Q.coeff Is‖ = 1 := by rw [hQ, if_pos hIsD, div_self h0, norm_one]
  obtain ⟨z, hz, hzQ⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.exists_norm_evalAt_eq_one Q hQ1 hQs
  refine ⟨z, hz, ?_⟩
  have hcoeff : PowerSeries.coeff d (subst (linearForm fun l => π * z l) f : PowerSeries E) =
      π ^ d * coeff Is f * MvPolynomial.eval z Q := by
    rw [coeff_linearSubst, finsum_eq_sum_of_support_subset _ (support_linearSubst_sub _ f d)]
    simp only [Q, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hId : I.degree = d := (memD I).1 hI
    rw [if_pos hId, prod_smul_pow, hId]
    field_simp
  rw [hcoeff, norm_mul, norm_mul, hzQ, mul_one, norm_pow]
  exact mul_le_mul_of_nonneg_left (hmax I₀ hI₀D) (by positivity)

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.LinearSubstitution
