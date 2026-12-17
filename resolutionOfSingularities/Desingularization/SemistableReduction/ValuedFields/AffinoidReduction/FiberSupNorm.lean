import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockConjugacy
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TaylorShiftIsometry
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

namespace FiberTaylor

section
variable {σ : Type} {E : Type u} [NormedField E]

lemma hasBoundedCoeffs_of_isRestricted {f : MvPowerSeries σ E} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : IsBounded f := by
  classical
  have hfin := hf 1 one_pos
  refine ⟨1 + ∑ I ∈ hfin.toFinset, ‖coeff I f‖, fun I => ?_⟩
  have hnn := Finset.sum_nonneg (s := hfin.toFinset) (fun I _ => norm_nonneg (coeff I f))
  by_cases hI : I ∈ hfin.toFinset
  · have := Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hI
    linarith
  · have : ‖coeff I f‖ < 1 := by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hI; exact hI
    linarith

lemma supNorm_congr_equiv {α β : Type} (e : α ≃ β) {F : MvPowerSeries α E} {G : MvPowerSeries β E}
    (h : ∀ I, coeff I F = coeff (Finsupp.mapDomain e I) G) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm G := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm
  have key : ∀ I, ‖coeff I F‖ = ‖coeff (Finsupp.equivCongrLeft e I) G‖ := fun I => by
    rw [h, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain]
  simp_rw [key]
  exact Equiv.iSup_comp (g := fun J => ‖coeff J G‖) (Finsupp.equivCongrLeft e)

lemma supNorm_map {Q : Type u} [NormedField Q] (ι : E →+* Q) (hι : ∀ x, ‖ι x‖ = ‖x‖)
    (f : MvPowerSeries σ E) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (map ι f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm
  simp [coeff_map, hι]

lemma hasBoundedCoeffs_map {Q : Type u} [NormedField Q] (ι : E →+* Q) (hι : ∀ x, ‖ι x‖ = ‖x‖)
    {f : MvPowerSeries σ E} (hf : IsBounded f) : IsBounded (map ι f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hι]; exact hC I⟩

lemma supNorm_sum_le [IsUltrametricDist E] {ι' : Type*} (s : Finset ι') (d : ι' → E)
    (F : ι' → MvPowerSeries σ E) (hF : ∀ i, IsBounded (F i) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (F i) ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, ‖d i‖ ≤ C) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ i ∈ s, d i • F i) ≤ C := by
  refine supNorm_le hC fun I => ?_
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, norm_mul]
  have h1 : ‖coeff I (F i)‖ ≤ 1 := (norm_coeff_le_supNorm (hF i).1 I).trans (hF i).2
  calc ‖d i‖ * ‖coeff I (F i)‖ ≤ ‖d i‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hd i
end

section
variable {m : ℕ} {Q : Type u} [NormedField Q]

lemma constantCoeff_subst_zero {τ : Fin m → series m Q} (h0 : ∀ l, constantCoeff (τ l) = 0)
    (f : series m Q) : constantCoeff (subst τ f) = constantCoeff f := by
  classical
  rw [constantCoeff_subst (hasSubst_of_constantCoeff_zero h0)]
  rw [finsum_eq_single _ (0 : Fin m →₀ ℕ)]
  · simp
  · intro d hd
    have hz : constantCoeff (d.prod fun s e => τ s ^ e) = 0 := by
      rw [Finsupp.prod, map_prod]
      obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.2 hd
      refine Finset.prod_eq_zero hs ?_
      rw [map_pow, h0, zero_pow (Finsupp.mem_support_iff.1 hs)]
    rw [hz, smul_zero]

variable [IsUltrametricDist Q]

lemma supNorm_subst_le {τ : Fin m → series m Q} (hτ : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ l) ∧ constantCoeff (τ l) = 0)
    {G : series m Q} (hG : IsBounded G) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst τ G) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm G ∧ IsBounded (subst τ G) := by
  have h0 : ∀ l, constantCoeff (τ l) = 0 := fun l => (hτ l).2
  have hA : IsAdmissible 0 τ := fun l => ⟨(hτ l).1, by rw [h0]; simp⟩
  rw [← comp_eq_subst h0]
  exact ⟨supNorm_comp_le hA le_rfl zero_le_one hG, hasBoundedCoeffs_comp hA le_rfl zero_le_one hG⟩

lemma supNorm_subst_eq {τ σ' : Fin m → series m Q} (hτ : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ l) ∧ constantCoeff (τ l) = 0)
    (hσ : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (σ' l) ∧ constantCoeff (σ' l) = 0) (hinv : ∀ l, subst σ' (τ l) = X l)
    {G : series m Q} (hG : IsBounded G) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst τ G) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm G := by
  obtain ⟨h1, hb⟩ := supNorm_subst_le hτ hG
  refine le_antisymm h1 ?_
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).2
  have hσs : HasSubst σ' := hasSubst_of_constantCoeff_zero fun l => (hσ l).2
  have e : subst σ' (subst τ G) = G := by
    rw [subst_comp_subst_apply hτs hσs]
    simp only [hinv]
    exact congrFun (subst_self (σ := Fin m) (R := Q)) G
  calc Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm G = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst σ' (subst τ G)) := by rw [e]
    _ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst τ G) := (supNorm_subst_le hσ hb).1
end

section
variable {n j : ℕ}

lemma coeff_fiber {R : Type u} [CommRing R] (f : series n R) (I : valuationVector n j →₀ ℕ) :
    coeff I (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f) = coeff (Finsupp.mapDomain Subtype.val I) f := rfl

lemma fiber_sum {R : Type u} [CommRing R] {ι' : Type*} (s : Finset ι') (f : ι' → series n R) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (f i) := by
  ext I
  simp [coeff_fiber, map_sum]

lemma fiber_map {R S : Type u} [CommRing R] [CommRing S] (ι : R →+* S) (f : series n R) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (map ι f) = map ι (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f) := by
  ext I
  simp [coeff_fiber, coeff_map]

lemma fiber_mul_base {R : Type u} [CommRing R] (g f : series n R)
    (hg : SupportedIn {m : Fin n | (m : ℕ) < j} g) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (g * f) = constantCoeff g • Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f := by
  classical
  ext I
  rw [coeff_fiber, coeff_mul, LinearMap.map_smul, coeff_fiber, smul_eq_mul]
  set D := Finsupp.mapDomain Subtype.val I with hD
  rw [Finset.sum_eq_single ((0 : Fin n →₀ ℕ), D)]
  · simp
  · rintro ⟨p1, p2⟩ hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p1 = 0
    · subst h1; simp at hp; exact absurd (by rw [hp]) hne
    · have hc0 : coeff p1 g = 0 := by
        by_contra hc
        obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 h1
        have hmj : (m : ℕ) < j := hg p1 hc m hm
        have hDm : m ∈ D.support := by
          rw [Finsupp.mem_support_iff] at hm ⊢
          rw [← hp]; simp only [Finsupp.add_apply]; omega
        have hx := Finsupp.mapDomain_support hDm
        simp only [Finset.mem_image] at hx
        obtain ⟨x, -, rfl⟩ := hx
        exact absurd x.2 (by omega)
      simp [hc0]
  · intro h; exact absurd (by simp) h

lemma evalAt_zero_point {E : Type u} [NormedField E] {σ : Type} (g : MvPowerSeries σ E) :
    evalAt (0 : σ → E) g = coeff 0 g := by
  classical
  unfold evalAt
  rw [tsum_eq_single (0 : σ →₀ ℕ)]
  · simp
  · intro I hI
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.2 hI
    have hz : (I.prod fun m e => (0 : σ → E) m ^ e) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero hs ?_
      simp [zero_pow (Finsupp.mem_support_iff.1 hs)]
    rw [hz, mul_zero]

lemma fiberAt_zero {P : Type u} [NormedField P] (hj : j ≤ n) (f : series n P) :
    fiberAt hj (0 : Fin j → P) f = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f := by
  ext I
  change evalAt (0 : Fin j → P) (coordinateValuation hj f I) = _
  rw [evalAt_zero_point, coeff_fiber]
  change coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val I) f = _
  simp
end

section
variable {σ : Type} {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist P]
  [IsUltrametricDist Q]

lemma orthogonal_ext (ι : P →+* Q) (hι : ∀ x, ‖ι x‖ = ‖x‖) {m : ℕ} (F : Fin m → MvPowerSeries σ P)
    (hF : ∀ i, IsBounded (F i) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (F i) ≤ 1)
    (horth : ∀ (c : Fin m → P) i, ‖c i‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ i', c i' • F i')) (d : Fin m → Q) (i : Fin m) :
    ‖d i‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ i', d i' • map ι (F i')) := by
  classical
  have hbd : IsBounded (∑ i', d i' • map ι (F i')) :=
    hasBoundedCoeffs_sum _ _ fun i' _ => hasBoundedCoeffs_smul _ (hasBoundedCoeffs_map ι hι (hF i').1)
  have hr : ∀ (c : Fin m → P) i (ε : ℝ), 0 < ε →
      ∃ I : σ →₀ ℕ, ‖c i‖ ≤ ‖∑ i', c i' * coeff I (F i')‖ + ε := by
    intro c i ε hε
    have hbd' : IsBounded (∑ i', c i' • F i') := hasBoundedCoeffs_sum _ _ fun i' _ => hasBoundedCoeffs_smul _ (hF i').1
    obtain ⟨I, hI⟩ := exists_lt_norm_coeff_of_lt_supNorm hbd' (c := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ i', c i' • F i') - ε) (by linarith)
    refine ⟨I, ?_⟩
    have e : coeff I (∑ i', c i' • F i') = ∑ i', c i' * coeff I (F i') := by simp [map_sum]
    rw [e] at hI
    linarith [horth c i]
  refine le_of_pow_le_pow (n := m) fun θ h0 h1 => ?_
  obtain ⟨f, hf⟩ := TaylorIsomorphism.exists_pivot m (fun (I : σ →₀ ℕ) i => coeff I (F i)) hr θ h0 h1
  have hf' : θ ^ m ≤ ‖Matrix.det (Matrix.of fun l i => coeff (f l) (F i))‖ := hf
  let N : Matrix (Fin m) (Fin m) Q := Matrix.of fun l i => ι (coeff (f l) (F i))
  have hdet : N.det = ι (Matrix.det (Matrix.of fun l i => coeff (f l) (F i))) := by
    rw [RingHom.map_det]; rfl
  have hent : ∀ l i, ‖N l i‖ ≤ 1 := fun l i => by
    simp only [N, Matrix.of_apply, hι]; exact (norm_coeff_le_supNorm (hF i).1 _).trans (hF i).2
  have hcr := TaylorIsomorphism.norm_cramer_le N hent d i (supNorm_nonneg _) fun l => by
    have hs : ∑ i', d i' * N l i' = coeff (f l) (∑ i', d i' • map ι (F i')) := by
      simp [N, map_sum, coeff_map]
    rw [hs]; exact norm_coeff_le_supNorm hbd _
  rw [hdet, hι] at hcr
  calc ‖d i‖ * θ ^ m = θ ^ m * ‖d i‖ := mul_comm _ _
    _ ≤ _ * ‖d i‖ := mul_le_mul_of_nonneg_right hf' (norm_nonneg _)
    _ ≤ _ := hcr
end

end FiberTaylor
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
