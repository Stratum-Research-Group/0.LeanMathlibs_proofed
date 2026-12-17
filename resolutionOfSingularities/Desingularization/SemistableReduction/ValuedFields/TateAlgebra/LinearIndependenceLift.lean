import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TruncationEvaluation
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RestrictedComposition
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section

lemma linearIndependent_map {K L : Type*} [Field K] [Field L] (φ : K →+* L) {ι σ : Type*}
    (v : ι → MvPowerSeries σ K) (hv : LinearIndependent K v) :
    LinearIndependent L (fun i => MvPowerSeries.map φ (v i)) := by
  classical
  let _ : Algebra K L := φ.toAlgebra
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hg i hi
  let W : Submodule K L := Submodule.span K (g '' (s : Set ι))
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K ((s.finite_toSet).image g)
  let b := Module.finBasis K W
  have hmem : ∀ i ∈ s, g i ∈ W := fun i hi => Submodule.subset_span ⟨i, hi, rfl⟩
  let c : ι → Fin (Module.finrank K W) → K := fun i β =>
    if h : i ∈ s then b.repr ⟨g i, hmem i h⟩ β else 0
  have hgc : ∀ i ∈ s, g i = ∑ β, φ (c i β) * (b β : L) := fun i hi => by
    have h1 := b.sum_repr ⟨g i, hmem i hi⟩
    have h2 := congrArg (Subtype.val) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [c, dif_pos hi, Algebra.smul_def]
    rfl
  have hbli : LinearIndependent K (fun β => (b β : L)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hd : ∀ β J, ∑ i ∈ s, c i β * coeff J (v i) = 0 := by
    intro β J
    have hJ := congrArg (coeff J) hg
    simp only [map_sum, coeff_smul, coeff_map, map_zero] at hJ
    have e : ∑ i ∈ s, g i * φ (coeff J (v i)) =
        ∑ β', φ (∑ i ∈ s, c i β' * coeff J (v i)) * (b β' : L) := by
      rw [Finset.sum_congr rfl fun i hi => by rw [hgc i hi]]
      simp only [Finset.sum_mul, map_sum, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e] at hJ
    have := Fintype.linearIndependent_iff.1 hbli (fun β' => ∑ i ∈ s, c i β' * coeff J (v i))
      (by rw [← hJ]; simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra])
    exact this β
  have hc0 : ∀ β, ∀ i ∈ s, c i β = 0 := fun β =>
    hv s (fun i => c i β) (by ext J; simp [hd β J])
  rw [hgc i hi]
  simp [hc0 _ i hi]

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {σ : Type}

def liftElement (f : MvPowerSeries σ F) (hf : integralElements f) : MvPowerSeries σ (stalk F) :=
  fun J => ⟨coeff J f, mem_integers.2 (hf J)⟩

lemma coeff_lift (f : MvPowerSeries σ F) (hf : integralElements f) (J : σ →₀ ℕ) :
    ((coeff J (liftElement f hf) : stalk F) : F) = coeff J f := rfl

lemma map_lift (f : MvPowerSeries σ F) (hf : integralElements f) :
    MvPowerSeries.map (stalk F).subtype (liftElement f hf) = f := by
  ext J; rw [coeff_map]; rfl

noncomputable def liftPolynomial {m : ℕ} (G : MvPolynomial (Fin m) F) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) :
    MvPolynomial (Fin m) (stalk F) :=
  ∑ I ∈ G.support, MvPolynomial.monomial I ⟨G.coeff I, mem_integers.2 (hG I)⟩

lemma map_lift_eval {m : ℕ} (G : MvPolynomial (Fin m) F) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) :
    MvPolynomial.map (stalk F).subtype (liftPolynomial G hG) = G := by
  rw [liftPolynomial, map_sum]
  simp only [MvPolynomial.map_monomial]
  conv_rhs => rw [G.as_sum]
  rfl

lemma map_aeval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (Y : Fin m → MvPowerSeries σ R) (G0 : MvPolynomial (Fin m) R) :
    MvPowerSeries.map f (MvPolynomial.aeval Y G0) =
      MvPolynomial.aeval (fun l => MvPowerSeries.map f (Y l)) (MvPolynomial.map f G0) := by
  induction G0 using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.algebraMap_apply]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X]

noncomputable def monicPolynomial {R : Type*} [CommRing R] {m : ℕ} (Y : Fin m → MvPowerSeries σ R)
    (I : Fin m →₀ ℕ) : MvPowerSeries σ R := ∏ l, Y l ^ I l

lemma aeval_eq_sum {R : Type*} [CommRing R] {m : ℕ} (Y : Fin m → MvPowerSeries σ R)
    (G : MvPolynomial (Fin m) R) :
    MvPolynomial.aeval Y G = ∑ I ∈ G.support, MvPolynomial.coeff I G • monicPolynomial Y I := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Algebra.smul_def]; rfl

lemma aeval_ne_zero {R : Type*} [CommRing R] {m : ℕ} {Y : Fin m → MvPowerSeries σ R}
    (hY : LinearIndependent R (monicPolynomial Y)) {G : MvPolynomial (Fin m) R} (hG : G ≠ 0) :
    MvPolynomial.aeval Y G ≠ 0 := by
  intro h
  rw [aeval_eq_sum] at h
  have := linearIndependent_iff'.1 hY G.support (fun I => MvPolynomial.coeff I G) h
  apply hG
  ext I
  by_cases hI : I ∈ G.support
  · rw [this I hI, MvPolynomial.coeff_zero_apply]
  · rw [MvPolynomial.notMem_support_iff.1 hI, MvPolynomial.coeff_zero_apply]

lemma integralSubring_add {f g : MvPowerSeries σ F} (hf : integralElements f) (hg : integralElements g) : integralElements (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma integralSubring_aeval {m : ℕ} {y : Fin m → MvPowerSeries σ F} (hy : ∀ l, integralElements (y l))
    (G : MvPolynomial (Fin m) F) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) : integralElements (MvPolynomial.aeval y G) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  intro J
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun I _ => ?_
  have h1 : integralElements (algebraMap F (MvPowerSeries σ F) (G.coeff I)) := fun K => by
    rw [algebraMap_powerSeries, coeff_C]; split_ifs
    · exact hG I
    · simp
  exact integralSubring_mul h1 (integralSubring_prod _ _ fun l => integralSubring_pow (hy l) _) J

lemma exists_coeff_norm_eq_one {m : ℕ} {f : series m F} (hR : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hI : integralElements f)
    (h1 : 1 ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f) : ∃ J, ‖coeff J f‖ = 1 := by
  classical
  by_contra hne
  push Not at hne
  have hlt : ∀ J, ‖coeff J f‖ < 1 := fun J => lt_of_le_of_ne (hI J) (hne J)
  obtain ⟨δ, hδ1, hδ⟩ : ∃ δ : ℝ, δ < 1 ∧ ∀ J, ‖coeff J f‖ ≤ δ := by
    set S := (hR (1 / 2) (by norm_num)).toFinset
    rcases S.eq_empty_or_nonempty with hS | hS
    · refine ⟨1 / 2, by norm_num, fun J => ?_⟩
      by_contra h; push Not at h
      have : J ∈ S := by simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq]; exact h.le
      rw [hS] at this; simp at this
    · obtain ⟨J₀, hJ₀, hmax⟩ := S.exists_max_image (fun J => ‖coeff J f‖) hS
      refine ⟨max (1 / 2) ‖coeff J₀ f‖, max_lt (by norm_num) (hlt J₀), fun J => ?_⟩
      by_cases h : 1 / 2 ≤ ‖coeff J f‖
      · exact le_max_of_le_right (hmax J (by simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq]; exact h))
      · push Not at h; exact le_max_of_le_left h.le
  have := supNorm_le (le_trans (norm_nonneg _) (hδ 0)) hδ
  linarith

end

section
variable {σ : Type}

lemma linearIndependent_of_aeval {R : Type*} [CommRing R] {m : ℕ} {Y : Fin m → MvPowerSeries σ R}
    (h : ∀ G : MvPolynomial (Fin m) R, MvPolynomial.aeval Y G = 0 → G = 0) :
    LinearIndependent R (monicPolynomial Y) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg I hI
  set G : MvPolynomial (Fin m) R := ∑ J ∈ s, MvPolynomial.monomial J (g J)
  have hG : MvPolynomial.aeval Y G = 0 := by
    rw [← hg]
    simp only [G, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Algebra.smul_def, monicPolynomial, Finsupp.prod_pow]
  have h0 := congrArg (MvPolynomial.coeff I) (h G hG)
  simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
    if_pos hI, MvPolynomial.coeff_zero_apply] at h0
  exact h0

variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)

noncomputable def inclusionValuationRing : stalk P →+* stalk Q :=
  i.restrict (stalk P) (stalk Q) fun x hx => mem_integers.2 (by rw [hi]; exact mem_integers.1 hx)

lemma inclusion_apply (x : stalk P) : ((inclusionValuationRing i hi x : stalk Q) : Q) = i x := rfl

lemma isLocalHom_algebraMap : IsLocalHom (inclusionValuationRing i hi) :=
  ⟨fun a ha => (isUnit_integers_iff a).2 (by rw [← hi]; exact (isUnit_integers_iff _).1 ha)⟩

include hi in
theorem linearIndependent_extend {m : ℕ} (y : Fin m → series m P) (hyR : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (y l)) (hyI : ∀ l, integralElements (y l))
    (hind : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPolynomial.aeval y G))
    (G : MvPolynomial (Fin m) Q) (I : Fin m →₀ ℕ) :
    ‖G.coeff I‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPolynomial.aeval (fun l => MvPowerSeries.map i (y l)) G) := by
  classical
  have := isLocalHom_algebraMap i hi
  set resP := IsLocalRing.residue (stalk P)
  set resQ := IsLocalRing.residue (stalk Q)
  set Yl : Fin m → series m (stalk P) := fun l => liftElement (y l) (hyI l)
  set yb : Fin m → series m (IsLocalRing.ResidueField (stalk P)) := fun l => MvPowerSeries.map resP (Yl l)
  have linP : LinearIndependent (IsLocalRing.ResidueField (stalk P)) (monicPolynomial yb) := by
    refine linearIndependent_of_aeval fun Gb hGb => ?_
    by_contra hne
    obtain ⟨G0, hG0⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective (R := stalk P)) Gb
    obtain ⟨I₁, hI₁⟩ := MvPolynomial.ne_zero_iff.1 hne
    set G1 := MvPolynomial.map (stalk P).subtype G0
    have hc : ∀ J, MvPolynomial.coeff J G1 = ((MvPolynomial.coeff J G0 : stalk P) : P) := fun J => by
      rw [MvPolynomial.coeff_map]; rfl
    have hG1 : ‖MvPolynomial.coeff I₁ G1‖ = 1 := by
      rw [hc, ← residue_ne_zero_iff]
      rw [← hG0, MvPolynomial.coeff_map] at hI₁; exact hI₁
    have hsup := hind G1 I₁
    rw [hG1] at hsup
    have hR : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (MvPolynomial.aeval y G1) := Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_aeval hyR G1
    have hI : integralElements (MvPolynomial.aeval y G1) :=
      integralSubring_aeval hyI G1 fun J => by rw [hc]; exact mem_integers.1 (MvPolynomial.coeff J G0).2
    obtain ⟨J, hJ⟩ := exists_coeff_norm_eq_one hR hI hsup
    have e1 : MvPowerSeries.map (stalk P).subtype (MvPolynomial.aeval Yl G0) = MvPolynomial.aeval y G1 := by
      rw [map_aeval]; simp only [Yl, map_lift]; rfl
    have e2 : MvPowerSeries.map resP (MvPolynomial.aeval Yl G0) = 0 := by
      rw [map_aeval, hG0]; exact hGb
    have h3 := congrArg (coeff J) e2
    rw [coeff_map, map_zero] at h3
    apply (residue_ne_zero_iff _).2 _ h3
    rw [← hJ, ← e1, coeff_map]; rfl
  set φκ := IsLocalRing.ResidueField.map (inclusionValuationRing i hi)
  have linQ : LinearIndependent (IsLocalRing.ResidueField (stalk Q)) (monicPolynomial fun l => MvPowerSeries.map φκ (yb l)) := by
    have h := linearIndependent_map φκ (monicPolynomial yb) linP
    have e : (fun I => MvPowerSeries.map φκ (monicPolynomial yb I)) = monicPolynomial fun l => MvPowerSeries.map φκ (yb l) := by
      funext I; simp only [monicPolynomial, map_prod, map_pow]
    rwa [e] at h
  by_cases hG0 : G = 0
  · rw [hG0, MvPolynomial.coeff_zero_apply, norm_zero]; exact supNorm_nonneg _
  obtain ⟨I₁, hI₁s, hI₁⟩ := G.support.exists_max_image (fun J => ‖MvPolynomial.coeff J G‖)
    (Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty]))
  set c₁ := MvPolynomial.coeff I₁ G
  have hc₁ : c₁ ≠ 0 := MvPolynomial.mem_support_iff.1 hI₁s
  set G' := c₁⁻¹ • G
  have hG'c : ∀ J, MvPolynomial.coeff J G' = c₁⁻¹ * MvPolynomial.coeff J G := fun J =>
    MvPolynomial.coeff_smul _ _ _
  have hG'1 : ∀ J, ‖MvPolynomial.coeff J G'‖ ≤ 1 := fun J => by
    rw [hG'c, norm_mul, norm_inv]
    by_cases hJ : J ∈ G.support
    · exact inv_mul_le_one_of_le₀ (hI₁ J hJ) (norm_nonneg _)
    · rw [MvPolynomial.notMem_support_iff.1 hJ]; simp
  have hG'I : MvPolynomial.coeff I₁ G' = 1 := by rw [hG'c, inv_mul_cancel₀ hc₁]
  set y' : Fin m → series m Q := fun l => MvPowerSeries.map i (y l)
  have hy'I : ∀ l, integralElements (y' l) := fun l J => by
    simp only [y', coeff_map, hi]; exact hyI l J
  have hFI : integralElements (MvPolynomial.aeval y' G') := integralSubring_aeval hy'I G' hG'1
  have hF1 : 1 ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPolynomial.aeval y' G') := by
    set G0 := liftPolynomial G' hG'1
    set Yq : Fin m → series m (stalk Q) := fun l => liftElement (y' l) (hy'I l)
    have e1 : MvPowerSeries.map (stalk Q).subtype (MvPolynomial.aeval Yq G0) = MvPolynomial.aeval y' G' := by
      rw [map_aeval, map_lift_eval]; simp only [Yq, map_lift]
    have e3 : (fun l => MvPowerSeries.map resQ (Yq l)) = fun l => MvPowerSeries.map φκ (yb l) := by
      funext l; ext J
      simp only [Yq, yb, Yl, coeff_map]
      rw [IsLocalRing.ResidueField.map_residue]
      rfl
    have hGb : MvPolynomial.map resQ G0 ≠ 0 := by
      rw [MvPolynomial.ne_zero_iff]
      refine ⟨I₁, ?_⟩
      rw [MvPolynomial.coeff_map, residue_ne_zero_iff]
      have : ((MvPolynomial.coeff I₁ G0 : stalk Q) : Q) = MvPolynomial.coeff I₁ G' := by
        have := congrArg (MvPolynomial.coeff I₁) (map_lift_eval G' hG'1)
        rw [MvPolynomial.coeff_map] at this; exact this
      rw [this, hG'I, norm_one]
    have hne := aeval_ne_zero linQ hGb
    rw [← e3, ← map_aeval] at hne
    obtain ⟨J, hJ⟩ : ∃ J, coeff J (MvPowerSeries.map resQ (MvPolynomial.aeval Yq G0)) ≠ 0 := by
      by_contra h; push Not at h; exact hne (MvPowerSeries.ext fun J => by rw [h J, map_zero])
    rw [coeff_map, residue_ne_zero_iff] at hJ
    have : ‖coeff J (MvPolynomial.aeval y' G')‖ = 1 := by
      rw [← hJ, ← e1, coeff_map]; rfl
    rw [← this]; exact norm_coeff_le_supNorm ⟨1, hFI⟩ J
  have hGG : G = c₁ • G' := by rw [smul_smul, mul_inv_cancel₀ hc₁, one_smul]
  have eF : MvPolynomial.aeval y' G = c₁ • MvPolynomial.aeval y' G' := by
    rw [hGG, map_smul]
  change _ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPolynomial.aeval y' G)
  rw [eF, supNorm_smul _ ⟨1, hFI⟩]
  by_cases hI : I ∈ G.support
  · calc ‖MvPolynomial.coeff I G‖ ≤ ‖c₁‖ := hI₁ I hI
      _ = ‖c₁‖ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hF1 (norm_nonneg _)
  · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]
    exact mul_nonneg (norm_nonneg _) (supNorm_nonneg _)

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
