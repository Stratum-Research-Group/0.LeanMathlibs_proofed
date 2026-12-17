import Desingularization.SemistableReduction.InitialFrames.FiniteTatePresentations
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.InitialFrames.OrthonormalTaylorExpansion
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

namespace FiberRestriction

section
variable {σ : Type} {E : Type u} [NormedField E]

lemma isBdd_of_isRestr {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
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

lemma supN_congr_equiv {α β : Type} (e : α ≃ β) {F : MvPowerSeries α E} {G : MvPowerSeries β E}
    (h : ∀ I, coeff I F = coeff (Finsupp.mapDomain e I) G) : Desingularization.NonarchimedeanAnalysis.supNorm F = Desingularization.NonarchimedeanAnalysis.supNorm G := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  have : ∀ I, ‖coeff I F‖ = ‖coeff (Finsupp.equivCongrLeft e I) G‖ := fun I => by
    rw [h, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain]
  simp_rw [this]
  exact Equiv.iSup_comp (g := fun J => ‖coeff J G‖) (Finsupp.equivCongrLeft e)

lemma supN_map {Q : Type u} [NormedField Q] (ι : E →+* Q) (hι : ∀ x, ‖ι x‖ = ‖x‖)
    (f : MvPowerSeries σ E) : Desingularization.NonarchimedeanAnalysis.supNorm (map ι f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; simp [coeff_map, hι]

lemma isBdd_map {Q : Type u} [NormedField Q] (ι : E →+* Q) (hι : ∀ x, ‖ι x‖ = ‖x‖)
    {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hι]; exact hC I⟩

lemma supN_sum_smul_le [IsUltrametricDist E] {ι' : Type*} (s : Finset ι') (d : ι' → E)
    (F : ι' → MvPowerSeries σ E) (hF : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (F i) ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, ‖d i‖ ≤ C) : Desingularization.NonarchimedeanAnalysis.supNorm (∑ i ∈ s, d i • F i) ≤ C := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hC fun I => ?_
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, norm_mul]
  have h1 : ‖coeff I (F i)‖ ≤ 1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hF i).1 I).trans (hF i).2
  calc ‖d i‖ * ‖coeff I (F i)‖ ≤ ‖d i‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hd i
end

section
variable {m : ℕ} {Q : Type u} [NormedField Q]

lemma constantCoeff_subst_of_constantCoeff_eq_zero {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} (h0 : ∀ l, constantCoeff (τ l) = 0)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) : constantCoeff (subst τ f) = constantCoeff f := by
  classical
  rw [constantCoeff_subst (hasSubst_of_constantCoeff_zero h0)]
  rw [finsum_eq_single _ (0 : Fin m →₀ ℕ)]
  · simp
  · intro d hd
    have : constantCoeff (d.prod fun s e => τ s ^ e) = 0 := by
      rw [Finsupp.prod, map_prod]
      obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.2 hd
      refine Finset.prod_eq_zero hs ?_
      rw [map_pow, h0, zero_pow (Finsupp.mem_support_iff.1 hs)]
    rw [this, smul_zero]

variable [IsUltrametricDist Q]

lemma supN_subst_le {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} (hτ : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ l) ∧ constantCoeff (τ l) = 0)
    {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G) : Desingularization.NonarchimedeanAnalysis.supNorm (subst τ G) ≤ Desingularization.NonarchimedeanAnalysis.supNorm G ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst τ G) := by
  have h0 : ∀ l, constantCoeff (τ l) = 0 := fun l => (hτ l).2
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ := fun l => ⟨(hτ l).1, by rw [h0]; simp⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0]
  exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA le_rfl zero_le_one hG, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one hG⟩

lemma supN_subst_eq {τ σ' : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} (hτ : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ l) ∧ constantCoeff (τ l) = 0)
    (hσ : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (σ' l) ∧ constantCoeff (σ' l) = 0) (hinv : ∀ l, subst σ' (τ l) = X l)
    {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G) : Desingularization.NonarchimedeanAnalysis.supNorm (subst τ G) = Desingularization.NonarchimedeanAnalysis.supNorm G := by
  obtain ⟨h1, hb⟩ := supN_subst_le hτ hG
  refine le_antisymm h1 ?_
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).2
  have hσs : HasSubst σ' := hasSubst_of_constantCoeff_zero fun l => (hσ l).2
  have e : subst σ' (subst τ G) = G := by
    rw [subst_comp_subst_apply hτs hσs]
    simp only [hinv]
    exact congrFun (subst_self (σ := Fin m) (R := Q)) G
  calc Desingularization.NonarchimedeanAnalysis.supNorm G = Desingularization.NonarchimedeanAnalysis.supNorm (subst σ' (subst τ G)) := by rw [e]
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst τ G) := (supN_subst_le hσ hb).1
end

section
variable {n j : ℕ}

lemma coeff_restrictFiber_eq_coeff_mapDomain {R : Type u} [CommRing R] (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    coeff I (restrictToFrameVariables (j := j) f) = coeff (Finsupp.mapDomain Subtype.val I) f := rfl

lemma restrictFiber_finset_sum {R : Type u} [CommRing R] {ι' : Type*} (s : Finset ι') (f : ι' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) :
    restrictToFrameVariables (j := j) (∑ i ∈ s, f i) = ∑ i ∈ s, restrictToFrameVariables (j := j) (f i) := by
  ext I; simp [coeff_restrictFiber_eq_coeff_mapDomain, map_sum]

lemma restrictFiber_mvPowerSeriesMap {R S : Type u} [CommRing R] [CommRing S] (ι : R →+* S) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) :
    restrictToFrameVariables (j := j) (map ι f) = map ι (restrictToFrameVariables (j := j) f) := by
  ext I; simp [coeff_restrictFiber_eq_coeff_mapDomain, coeff_map]

lemma restrictFiber_mul_eq_constantCoeff_smul {R : Type u} [CommRing R] (g f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R)
    (hg : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} g) :
    restrictToFrameVariables (j := j) (g * f) = constantCoeff g • restrictToFrameVariables (j := j) f := by
  classical
  ext I
  rw [coeff_restrictFiber_eq_coeff_mapDomain, coeff_mul, LinearMap.map_smul, coeff_restrictFiber_eq_coeff_mapDomain, smul_eq_mul]
  set D := Finsupp.mapDomain Subtype.val I with hD
  rw [Finset.sum_eq_single ((0 : Fin n →₀ ℕ), D)]
  · simp
  · rintro ⟨p1, p2⟩ hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p1 = 0
    · subst h1; simp at hp; exact absurd (by rw [hp]) hne
    · have : coeff p1 g = 0 := by
        by_contra hc
        obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 h1
        have hmj : (m : ℕ) < j := hg p1 hc m hm
        have hDm : m ∈ D.support := by
          rw [Finsupp.mem_support_iff] at hm ⊢
          rw [← hp]; simp only [Finsupp.add_apply]; omega
        have := Finsupp.mapDomain_support hDm
        simp only [Finset.mem_image] at this
        obtain ⟨x, -, rfl⟩ := this
        exact absurd x.2 (by omega)
      simp [this]
  · intro h; exact absurd (by simp) h

lemma evalAt_zero {E : Type u} [NormedField E] {σ : Type} (g : MvPowerSeries σ E) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → E) g = coeff 0 g := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [tsum_eq_single (0 : σ →₀ ℕ)]
  · simp
  · intro I hI
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.2 hI
    have : (I.prod fun m e => (0 : σ → E) m ^ e) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero hs ?_
      simp [zero_pow (Finsupp.mem_support_iff.1 hs)]
    rw [this, mul_zero]

lemma restrictFiberAt_zero {P : Type u} [NormedField P] (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    restrictFiberAt hj (0 : Fin j → P) f = restrictToFrameVariables (j := j) f := by
  ext I
  change Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (frameCoeff hj f I) = _
  rw [evalAt_zero, coeff_restrictFiber_eq_coeff_mapDomain]
  change coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val I) f = _
  simp
end

section
variable {σ : Type} {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist P]
  [IsUltrametricDist Q]

lemma norm_le_supN_sum_smul_map_of_orthonormal (ι : P →+* Q) (hι : ∀ x, ‖ι x‖ = ‖x‖) {m : ℕ} (F : Fin m → MvPowerSeries σ P)
    (hF : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (F i) ≤ 1)
    (horth : ∀ (c : Fin m → P) i, ‖c i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', c i' • F i')) (d : Fin m → Q) (i : Fin m) :
    ‖d i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', d i' • map ι (F i')) := by
  classical
  have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i', d i' • map ι (F i')) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i' _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (isBdd_map ι hι (hF i').1)
  have hr : ∀ (c : Fin m → P) i (ε : ℝ), 0 < ε →
      ∃ I : σ →₀ ℕ, ‖c i‖ ≤ ‖∑ i', c i' * coeff I (F i')‖ + ε := by
    intro c i ε hε
    have hbd' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i', c i' • F i') := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i' _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hF i').1
    obtain ⟨I, hI⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hbd' (c := Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', c i' • F i') - ε) (by linarith)
    refine ⟨I, ?_⟩
    have e : coeff I (∑ i', c i' • F i') = ∑ i', c i' * coeff I (F i') := by simp [map_sum]
    rw [e] at hI
    linarith [horth c i]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.le_of_forall_mul_pow_le (n := m) fun θ h0 h1 => ?_
  obtain ⟨f, hf⟩ := TaylorIsometry.exists_norm_det_ge_pow m (fun (I : σ →₀ ℕ) i => coeff I (F i)) hr θ h0 h1
  have hf' : θ ^ m ≤ ‖Matrix.det (Matrix.of fun l i => coeff (f l) (F i))‖ := hf
  let N : Matrix (Fin m) (Fin m) Q := Matrix.of fun l i => ι (coeff (f l) (F i))
  have hdet : N.det = ι (Matrix.det (Matrix.of fun l i => coeff (f l) (F i))) := by
    rw [RingHom.map_det]; rfl
  have hent : ∀ l i, ‖N l i‖ ≤ 1 := fun l i => by
    simp only [N, Matrix.of_apply, hι]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hF i).1 _).trans (hF i).2
  have hcr := TaylorIsometry.norm_det_mul_norm_le N hent d i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun l => by
    have : ∑ i', d i' * N l i' = coeff (f l) (∑ i', d i' • map ι (F i')) := by
      simp [N, map_sum, coeff_map]
    rw [this]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hbd _
  rw [hdet, hι] at hcr
  calc ‖d i‖ * θ ^ m = θ ^ m * ‖d i‖ := mul_comm _ _
    _ ≤ _ * ‖d i‖ := mul_le_mul_of_nonneg_right hf' (norm_nonneg _)
    _ ≤ _ := hcr
end

end FiberRestriction
end Desingularization.SemistableReduction.AffinoidFrames
