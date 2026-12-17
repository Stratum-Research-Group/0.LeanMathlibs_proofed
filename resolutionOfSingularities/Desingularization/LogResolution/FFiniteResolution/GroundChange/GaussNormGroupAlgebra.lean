import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairAgreement
import Desingularization.LogResolution.SphericallyCompleteFields.FrameApproxOfPairInvariance
import Desingularization.LogResolution.SphericallyCompleteFields.EmbeddingPairInvariance
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
universe u

section

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GaussNormGroupAlgebra

section
variable {N : Type u} [NormedField N] [IsUltrametricDist N]

noncomputable def expWeight (γ : ℝ) : ℝ≥0 := ⟨Real.exp γ, (Real.exp_pos γ).le⟩

lemma coe_expWeight (γ : ℝ) : (expWeight γ : ℝ) = Real.exp γ := rfl

lemma expWeight_pos (γ : ℝ) : 0 < expWeight γ := by
  rw [← NNReal.coe_pos, coe_expWeight]; exact Real.exp_pos γ

lemma expWeight_add (a b : ℝ) : expWeight (a + b) = expWeight a * expWeight b := NNReal.eq (by simp [coe_expWeight, Real.exp_add])

lemma expWeight_zero : expWeight 0 = 1 := NNReal.eq (by simp [coe_expWeight])

noncomputable def weightedCoeff (f : AddMonoidAlgebra N ℝ) (γ : ℝ) : ℝ≥0 := ‖f.coeff γ‖₊ * expWeight γ

noncomputable def gaussNorm (f : AddMonoidAlgebra N ℝ) : ℝ≥0 := f.coeff.support.sup (weightedCoeff f)

lemma weightedCoeff_le_gaussNorm (f : AddMonoidAlgebra N ℝ) (γ : ℝ) : weightedCoeff f γ ≤ gaussNorm f := by
  by_cases h : γ ∈ f.coeff.support
  · exact Finset.le_sup (f := weightedCoeff f) h
  · rw [Finsupp.notMem_support_iff] at h; simp [weightedCoeff, h]

lemma gaussNorm_le {f : AddMonoidAlgebra N ℝ} {C : ℝ≥0} (h : ∀ γ, weightedCoeff f γ ≤ C) : gaussNorm f ≤ C :=
  Finset.sup_le fun γ _ => h γ

lemma gaussNorm_zero : gaussNorm (0 : AddMonoidAlgebra N ℝ) = 0 := by
  refine le_antisymm (gaussNorm_le fun γ => ?_) zero_le
  simp [weightedCoeff]

lemma weightedCoeff_single (γ δ : ℝ) (b : N) :
    weightedCoeff (AddMonoidAlgebra.single γ b) δ = if γ = δ then ‖b‖₊ * expWeight γ else 0 := by
  unfold weightedCoeff
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · simp

lemma gaussNorm_single (γ : ℝ) (b : N) : gaussNorm (AddMonoidAlgebra.single γ b) = ‖b‖₊ * expWeight γ := by
  refine le_antisymm (gaussNorm_le fun δ => ?_) ?_
  · rw [weightedCoeff_single]; split_ifs <;> simp
  · have := weightedCoeff_le_gaussNorm (AddMonoidAlgebra.single γ b) γ
    rwa [weightedCoeff_single, if_pos rfl] at this

lemma gaussNorm_one : gaussNorm (1 : AddMonoidAlgebra N ℝ) = 1 := by
  rw [AddMonoidAlgebra.one_def, gaussNorm_single, expWeight_zero]; simp

lemma gaussNorm_add_le (f g : AddMonoidAlgebra N ℝ) : gaussNorm (f + g) ≤ max (gaussNorm f) (gaussNorm g) := by
  refine gaussNorm_le fun γ => ?_
  unfold weightedCoeff
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  calc ‖f.coeff γ + g.coeff γ‖₊ * expWeight γ ≤ max ‖f.coeff γ‖₊ ‖g.coeff γ‖₊ * expWeight γ :=
        by gcongr; exact IsUltrametricDist.nnnorm_add_le_max _ _
    _ = max (weightedCoeff f γ) (weightedCoeff g γ) := by rw [max_mul_of_nonneg _ _ zero_le]; rfl
    _ ≤ max (gaussNorm f) (gaussNorm g) := max_le_max (weightedCoeff_le_gaussNorm f γ) (weightedCoeff_le_gaussNorm g γ)

lemma gaussNorm_pos {f : AddMonoidAlgebra N ℝ} (hf : f ≠ 0) : 0 < gaussNorm f := by
  have : f.coeff ≠ 0 := fun h => hf (AddMonoidAlgebra.coeff_injective (by rw [h]; rfl))
  obtain ⟨γ, hγ⟩ := Finsupp.support_nonempty_iff.2 this
  refine lt_of_lt_of_le ?_ (weightedCoeff_le_gaussNorm f γ)
  exact mul_pos (nnnorm_pos.2 (Finsupp.mem_support_iff.1 hγ)) (expWeight_pos γ)

lemma nnnorm_sum_mul_le_of_forall_le {ι : Type*} (s : Finset ι) (t : ι → N) {E C : ℝ≥0} (hE : 0 < E)
    (h : ∀ i ∈ s, ‖t i‖₊ * E ≤ C) : ‖∑ i ∈ s, t i‖₊ * E ≤ C := by
  have : ‖∑ i ∈ s, t i‖₊ ≤ C / E :=
    IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i hi => (le_div_iff₀ hE).2 (h i hi)
  exact (le_div_iff₀ hE).1 this

end

section
variable {N : Type u} [NormedField N] [IsUltrametricDist N]

lemma coeff_mul_eq_sum (f g : AddMonoidAlgebra N ℝ) (x : ℝ) :
    (f * g).coeff x = ∑ p ∈ f.coeff.support ×ˢ g.coeff.support,
      (if p.1 + p.2 = x then f.coeff p.1 * g.coeff p.2 else 0) := by
  rw [AddMonoidAlgebra.coeff_mul, Finset.sum_product]
  rfl

lemma gaussNorm_mul_le (f g : AddMonoidAlgebra N ℝ) : gaussNorm (f * g) ≤ gaussNorm f * gaussNorm g := by
  refine gaussNorm_le fun x => ?_
  unfold weightedCoeff
  rw [coeff_mul_eq_sum]
  refine nnnorm_sum_mul_le_of_forall_le _ _ (expWeight_pos x) fun p _ => ?_
  split_ifs with h
  · rw [nnnorm_mul, ← h, expWeight_add]
    calc ‖f.coeff p.1‖₊ * ‖g.coeff p.2‖₊ * (expWeight p.1 * expWeight p.2) = weightedCoeff f p.1 * weightedCoeff g p.2 := by
          unfold weightedCoeff; ring
      _ ≤ gaussNorm f * gaussNorm g := mul_le_mul' (weightedCoeff_le_gaussNorm f _) (weightedCoeff_le_gaussNorm g _)
  · simp

lemma exists_weightedCoeff_eq_gaussNorm (f : AddMonoidAlgebra N ℝ) (hf : f ≠ 0) :
    ∃ a0, weightedCoeff f a0 = gaussNorm f ∧ ∀ a, a0 < a → weightedCoeff f a < gaussNorm f := by
  have hc : f.coeff ≠ 0 := fun h => hf (AddMonoidAlgebra.coeff_injective (by rw [h]; rfl))
  have hne : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 hc
  obtain ⟨γ, hγ, hγe⟩ := Finset.exists_mem_eq_sup _ hne (weightedCoeff f)
  have hS : (f.coeff.support.filter (fun γ => weightedCoeff f γ = gaussNorm f)).Nonempty :=
    ⟨γ, Finset.mem_filter.2 ⟨hγ, hγe.symm⟩⟩
  refine ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2, fun a ha => ?_⟩
  refine lt_of_le_of_ne (weightedCoeff_le_gaussNorm f a) fun he => ?_
  by_cases hs : a ∈ f.coeff.support
  · have hm : a ∈ f.coeff.support.filter (fun γ => weightedCoeff f γ = gaussNorm f) := Finset.mem_filter.2 ⟨hs, he⟩
    exact absurd (Finset.le_max' _ a hm) (not_le.2 ha)
  · rw [Finsupp.notMem_support_iff] at hs
    have h0 : weightedCoeff f a = 0 := by simp [weightedCoeff, hs]
    rw [h0] at he; exact (gaussNorm_pos hf).ne he

lemma mem_support_of_weightedCoeff_eq_gaussNorm {f : AddMonoidAlgebra N ℝ} (hf : f ≠ 0) {a0 : ℝ} (h : weightedCoeff f a0 = gaussNorm f) :
    a0 ∈ f.coeff.support := by
  rw [Finsupp.mem_support_iff]
  intro h0
  have : weightedCoeff f a0 = 0 := by simp [weightedCoeff, h0]
  rw [this] at h; exact (gaussNorm_pos hf).ne h

lemma gaussNorm_mul (f g : AddMonoidAlgebra N ℝ) : gaussNorm (f * g) = gaussNorm f * gaussNorm g := by
  by_cases hf : f = 0
  · simp [hf, gaussNorm_zero]
  by_cases hg : g = 0
  · simp [hg, gaussNorm_zero]
  refine le_antisymm (gaussNorm_mul_le f g) ?_
  obtain ⟨a0, ha0, hfa⟩ := exists_weightedCoeff_eq_gaussNorm f hf
  obtain ⟨b0, hb0, hgb⟩ := exists_weightedCoeff_eq_gaussNorm g hg
  have hfp := gaussNorm_pos hf
  have hgp := gaussNorm_pos hg
  have hmem : (a0, b0) ∈ f.coeff.support ×ˢ g.coeff.support :=
    Finset.mem_product.2 ⟨mem_support_of_weightedCoeff_eq_gaussNorm hf ha0, mem_support_of_weightedCoeff_eq_gaussNorm hg hb0⟩
  set E := (f.coeff.support ×ˢ g.coeff.support).erase (a0, b0) with hE
  set T : ℝ × ℝ → N := fun p => if p.1 + p.2 = a0 + b0 then f.coeff p.1 * g.coeff p.2 else 0 with hT
  have hcoef : (f * g).coeff (a0 + b0) = T (a0, b0) + ∑ p ∈ E, T p := by
    rw [coeff_mul_eq_sum, hE, Finset.add_sum_erase _ _ hmem]
  have hT0 : ‖T (a0, b0)‖₊ * expWeight (a0 + b0) = gaussNorm f * gaussNorm g := by
    simp only [hT, if_pos rfl]
    rw [nnnorm_mul, expWeight_add, ← ha0, ← hb0]; unfold weightedCoeff; ring
  have hlt : ∀ p ∈ E, ‖T p‖₊ * expWeight (a0 + b0) < gaussNorm f * gaussNorm g := by
    intro p hp
    have hpne := Finset.ne_of_mem_erase hp
    simp only [hT]
    split_ifs with h
    · rw [nnnorm_mul, ← h, expWeight_add]
      have e : ‖f.coeff p.1‖₊ * ‖g.coeff p.2‖₊ * (expWeight p.1 * expWeight p.2) = weightedCoeff f p.1 * weightedCoeff g p.2 := by
        unfold weightedCoeff; ring
      rw [e]
      rcases lt_trichotomy p.1 a0 with h1 | h1 | h1
      · have h2 : b0 < p.2 := by linarith
        calc weightedCoeff f p.1 * weightedCoeff g p.2 ≤ gaussNorm f * weightedCoeff g p.2 := by gcongr; exact weightedCoeff_le_gaussNorm f _
          _ < gaussNorm f * gaussNorm g := mul_lt_mul_of_pos_left (hgb _ h2) hfp
      · exfalso; apply hpne
        have h2 : p.2 = b0 := by linarith
        exact Prod.ext h1 h2
      · calc weightedCoeff f p.1 * weightedCoeff g p.2 ≤ weightedCoeff f p.1 * gaussNorm g := by gcongr; exact weightedCoeff_le_gaussNorm g _
          _ < gaussNorm f * gaussNorm g := mul_lt_mul_of_pos_right (hfa _ h1) hgp
    · simp only [nnnorm_zero, zero_mul]; exact mul_pos hfp hgp
  have hR : ‖∑ p ∈ E, T p‖₊ * expWeight (a0 + b0) < gaussNorm f * gaussNorm g := by
    rcases Finset.eq_empty_or_nonempty E with he | he
    · rw [he, Finset.sum_empty, nnnorm_zero, zero_mul]; exact mul_pos hfp hgp
    · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty he T
      have hle' : ‖∑ p ∈ E, T p‖₊ ≤ ‖T i‖₊ := hle
      exact lt_of_le_of_lt (by gcongr) (hlt i hi)
  have hne : ‖∑ p ∈ E, T p‖₊ < ‖T (a0, b0)‖₊ := by
    have h' := hR
    rw [← hT0] at h'
    exact lt_of_mul_lt_mul_right h' zero_le
  have hx : weightedCoeff (f * g) (a0 + b0) = gaussNorm f * gaussNorm g := by
    unfold weightedCoeff
    rw [hcoef, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm hne.ne', max_eq_left hne.le, hT0]
  rw [← hx]; exact weightedCoeff_le_gaussNorm _ _

lemma gaussNorm_eq_zero {f : AddMonoidAlgebra N ℝ} : gaussNorm f = 0 ↔ f = 0 :=
  ⟨fun h => by_contra fun hf => (gaussNorm_pos hf).ne' h, fun h => by rw [h, gaussNorm_zero]⟩

end

section
variable (N : Type u) [NormedField N] [IsUltrametricDist N]

noncomputable def gaussValuation : Valuation (AddMonoidAlgebra N ℝ) ℝ≥0 where
  toFun := gaussNorm
  map_zero' := gaussNorm_zero
  map_one' := gaussNorm_one
  map_mul' := gaussNorm_mul
  map_add_le_max' := gaussNorm_add_le

lemma gaussValuation_apply (f : AddMonoidAlgebra N ℝ) : gaussValuation N f = gaussNorm f := rfl

scoped instance instNoZeroDivisorsAddMonoidAlgebra : NoZeroDivisors (AddMonoidAlgebra N ℝ) := ⟨fun {f g} h => by
  have := congrArg gaussNorm h
  rw [gaussNorm_mul, gaussNorm_zero] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact Or.inl (gaussNorm_eq_zero.1 h1)
  · exact Or.inr (gaussNorm_eq_zero.1 h1)⟩

scoped instance instIsDomainAddMonoidAlgebra : IsDomain (AddMonoidAlgebra N ℝ) := NoZeroDivisors.to_isDomain _

abbrev GroupAlgebraFractionField := FractionRing (AddMonoidAlgebra N ℝ)

lemma nonZeroDivisors_le_primeCompl_supp_gaussValuation : nonZeroDivisors (AddMonoidAlgebra N ℝ) ≤ (gaussValuation N).supp.primeCompl := fun x hx => by
  show x ∉ (gaussValuation N).supp
  rw [Valuation.mem_supp_iff, gaussValuation_apply]
  exact fun h => nonZeroDivisors.ne_zero hx (gaussNorm_eq_zero.1 h)

noncomputable def gaussValuationFraction : Valuation (GroupAlgebraFractionField N) ℝ≥0 := (gaussValuation N).extendToLocalization (nonZeroDivisors_le_primeCompl_supp_gaussValuation N) (GroupAlgebraFractionField N)

lemma gaussValuationFraction_algebraMap (f : AddMonoidAlgebra N ℝ) : gaussValuationFraction N (algebraMap _ (GroupAlgebraFractionField N) f) = gaussNorm f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

noncomputable def gaussAbsoluteValue : AbsoluteValue (GroupAlgebraFractionField N) ℝ where
  toFun x := (gaussValuationFraction N x : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := (gaussValuationFraction N x).2
  eq_zero' x := by simp only [NNReal.coe_eq_zero]; exact Valuation.zero_iff _
  add_le' x y := by
    have h := (gaussValuationFraction N).map_add x y
    calc (gaussValuationFraction N (x + y) : ℝ) ≤ max (gaussValuationFraction N x : ℝ) (gaussValuationFraction N y) := by exact_mod_cast h
      _ ≤ _ := max_le_add_of_nonneg (gaussValuationFraction N x).2 (gaussValuationFraction N y).2

noncomputable scoped instance instNormedFieldGroupAlgebraFractionField : NormedField (GroupAlgebraFractionField N) := (gaussAbsoluteValue N).toNormedField

lemma norm_eq_gaussValuationFraction (x : GroupAlgebraFractionField N) : ‖x‖ = (gaussValuationFraction N x : ℝ) := rfl

scoped instance instIsUltrametricDistGroupAlgebraFractionField : IsUltrametricDist (GroupAlgebraFractionField N) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [norm_eq_gaussValuationFraction, norm_eq_gaussValuationFraction, norm_eq_gaussValuationFraction]; exact_mod_cast (gaussValuationFraction N).map_add x y

abbrev GaussCompletion := UniformSpace.Completion (GroupAlgebraFractionField N)

scoped instance instIsUltrametricDistGaussCompletion : IsUltrametricDist (GaussCompletion N) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    refine UniformSpace.Completion.induction_on₂ x y ?_ fun a b => ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact IsUltrametricDist.norm_add_le_max a b

noncomputable def toCompletion : AddMonoidAlgebra N ℝ →+* GaussCompletion N :=
  UniformSpace.Completion.coeRingHom.comp (algebraMap _ (GroupAlgebraFractionField N))

lemma norm_toCompletion (f : AddMonoidAlgebra N ℝ) : ‖toCompletion N f‖ = (gaussNorm f : ℝ) := by
  show ‖((algebraMap _ (GroupAlgebraFractionField N) f : GroupAlgebraFractionField N) : GaussCompletion N)‖ = _
  rw [UniformSpace.Completion.norm_coe, norm_eq_gaussValuationFraction, gaussValuationFraction_algebraMap]

noncomputable def const : N →+* AddMonoidAlgebra N ℝ where
  toFun b := AddMonoidAlgebra.single 0 b
  map_one' := AddMonoidAlgebra.one_def.symm
  map_mul' a b := by rw [AddMonoidAlgebra.single_mul_single, add_zero]
  map_zero' := AddMonoidAlgebra.single_zero 0
  map_add' a b := AddMonoidAlgebra.single_add 0 a b

lemma const_apply (b : N) : const N b = AddMonoidAlgebra.single 0 b := rfl

noncomputable def embedding : N →+* GaussCompletion N := (toCompletion N).comp (const N)

lemma norm_embedding (x : N) : ‖embedding N x‖ = ‖x‖ := by
  show ‖toCompletion N (const N x)‖ = ‖x‖
  rw [norm_toCompletion, const_apply, gaussNorm_single, expWeight_zero, mul_one, coe_nnnorm]

noncomputable def monomialSection : Multiplicative ℝ →* (GaussCompletion N)ˣ :=
  ((toCompletion N).toMonoidHom.comp (AddMonoidAlgebra.of N ℝ)).toHomUnits

lemma coe_monomialSection (a : Multiplicative ℝ) :
    ((monomialSection N a : (GaussCompletion N)ˣ) : GaussCompletion N) = toCompletion N (AddMonoidAlgebra.single (Multiplicative.toAdd a) 1) := rfl

lemma norm_monomialSection (a : Multiplicative ℝ) :
    ‖((monomialSection N a : (GaussCompletion N)ˣ) : GaussCompletion N)‖ = Real.exp (Multiplicative.toAdd a) := by
  rw [coe_monomialSection, norm_toCompletion, gaussNorm_single, nnnorm_one, one_mul, coe_expWeight]

end

section
variable (N : Type u) [NormedField N] [IsUltrametricDist N]

lemma coeff_sum_single_apply {n : ℕ} (b : Fin n → N) (γ : Fin n → ℝ) (hγ : Function.Injective γ) (j : Fin n) :
    (∑ i, AddMonoidAlgebra.single (γ i) (b i)).coeff (γ j) = b j := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single j]
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · intro i _ hij
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (fun h => hij (hγ h))]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma coeff_sum_single_eq_zero {n : ℕ} (b : Fin n → N) (γ : Fin n → ℝ) (δ : ℝ) (hδ : ∀ j, γ j ≠ δ) :
    (∑ i, AddMonoidAlgebra.single (γ i) (b i)).coeff δ = 0 := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (hδ i)]

lemma gaussNorm_sum_single {n : ℕ} (b : Fin n → N) (γ : Fin n → ℝ) (hγ : Function.Injective γ) :
    (gaussNorm (∑ i, AddMonoidAlgebra.single (γ i) (b i)) : ℝ) = ⨆ i, ‖b i‖ * Real.exp (γ i) := by
  set S := ∑ i, AddMonoidAlgebra.single (γ i) (b i)
  set X := ⨆ i, ‖b i‖ * Real.exp (γ i)
  have hX : 0 ≤ X := Real.iSup_nonneg fun i => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hj : ∀ j, (weightedCoeff S (γ j) : ℝ) = ‖b j‖ * Real.exp (γ j) := fun j => by
    unfold weightedCoeff; rw [coeff_sum_single_apply N b γ hγ j]; simp [coe_expWeight]
  refine le_antisymm ?_ ?_
  · have key : ∀ δ, (weightedCoeff S δ : ℝ) ≤ X := by
      intro δ
      by_cases h : ∃ j, γ j = δ
      · obtain ⟨j, rfl⟩ := h
        rw [hj]; exact le_ciSup (Set.finite_range (fun i => ‖b i‖ * Real.exp (γ i))).bddAbove j
      · push Not at h
        have : weightedCoeff S δ = 0 := by unfold weightedCoeff; rw [coeff_sum_single_eq_zero N b γ δ h]; simp
        rw [this, NNReal.coe_zero]; exact hX
    have : gaussNorm S ≤ X.toNNReal := gaussNorm_le fun δ => (Real.le_toNNReal_iff_coe_le hX).2 (key δ)
    calc (gaussNorm S : ℝ) ≤ (X.toNNReal : ℝ) := by exact_mod_cast this
      _ = X := Real.coe_toNNReal _ hX
  · rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · rw [show X = 0 from Real.iSup_of_isEmpty _]; exact (gaussNorm S).2
    · refine ciSup_le fun j => ?_
      rw [← hj]; exact_mod_cast weightedCoeff_le_gaussNorm S (γ j)

lemma toCompletion_single (γ : ℝ) (b : N) :
    toCompletion N (AddMonoidAlgebra.single γ b) = embedding N b * ((monomialSection N (Multiplicative.ofAdd γ) : (GaussCompletion N)ˣ) : GaussCompletion N) := by
  rw [coe_monomialSection, embedding, RingHom.comp_apply, const_apply, ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add,
    mul_one]
  rfl

lemma isGaussSection_monomialSection : IsGaussSection (embedding N).fieldRange (monomialSection N) := by
  intro n a γ hγ
  have hb : ∀ i, ∃ x : N, embedding N x = (a i : GaussCompletion N) := fun i => RingHom.mem_fieldRange.1 (a i).2
  choose b hb using hb
  have e : ∑ i, (a i : GaussCompletion N) * ((monomialSection N (Multiplicative.ofAdd (γ i)) : (GaussCompletion N)ˣ) : GaussCompletion N) =
      toCompletion N (∑ i, AddMonoidAlgebra.single (γ i) (b i)) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [toCompletion_single, hb]
  rw [e, norm_toCompletion, gaussNorm_sum_single N b γ hγ]
  refine iSup_congr fun i => ?_
  rw [← hb, norm_embedding]

lemma toCompletion_mem_fieldRange_sup_closure (f : AddMonoidAlgebra N ℝ) :
    toCompletion N f ∈ (embedding N).fieldRange ⊔ Subfield.closure (Set.range fun a => ((monomialSection N a : (GaussCompletion N)ˣ) : GaussCompletion N)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single γ b =>
    rw [toCompletion_single]
    exact mul_mem ((le_sup_left : (embedding N).fieldRange ≤ _) ⟨b, rfl⟩)
      ((le_sup_right : _ ≤ (embedding N).fieldRange ⊔ _) (Subfield.subset_closure ⟨_, rfl⟩))

lemma exists_norm_sub_lt_of_mem_fieldRange_sup_closure (y : GaussCompletion N) (ε : ℝ) (hε : 0 < ε) :
    ∃ z ∈ (embedding N).fieldRange ⊔ Subfield.closure (Set.range fun a => ((monomialSection N a : (GaussCompletion N)ˣ) : GaussCompletion N)),
      ‖y - z‖ < ε := by
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.1 UniformSpace.Completion.denseRange_coe y ε hε
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (AddMonoidAlgebra N ℝ)) x
  refine ⟨toCompletion N r / toCompletion N s, div_mem (toCompletion_mem_fieldRange_sup_closure N r) (toCompletion_mem_fieldRange_sup_closure N s), ?_⟩
  rw [← dist_eq_norm]
  convert hx using 2
  show toCompletion N r / toCompletion N s = ((IsLocalization.mk' (GroupAlgebraFractionField N) r s : GroupAlgebraFractionField N) : GaussCompletion N)
  rw [IsFractionRing.mk'_eq_div]
  exact (map_div₀ (UniformSpace.Completion.coeRingHom (α := GroupAlgebraFractionField N)) _ _).symm

end

theorem existsGaussSectionExtension : ExistsGaussSectionExtension.{u} := by
  intro N _ _
  exact ⟨GaussCompletion N, inferInstance, inferInstance, inferInstance, embedding N, monomialSection N, norm_embedding N, norm_monomialSection N,
    isGaussSection_monomialSection N, exists_norm_sub_lt_of_mem_fieldRange_sup_closure N⟩

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GaussNormGroupAlgebra
end

section

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedLowerTriangularApproximation

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] {m : ℕ}

private lemma div_mul_div_cancel_of_pos {c : Fin m → ℝ} (hcp : ∀ a, 0 < c a) (a k l : Fin m) :
    c a / c k * (c k / c l) = c a / c l := by
  rw [div_mul_div_comm, mul_comm (c a) (c k), mul_div_mul_left _ _ (hcp k).ne']

private lemma div_pos_of_forall_pos {c : Fin m → ℝ} (hcp : ∀ a, 0 < c a) (a l : Fin m) : 0 < c a / c l :=
  div_pos (hcp a) (hcp l)

private lemma div_self_of_forall_pos {c : Fin m → ℝ} (hcp : ∀ a, 0 < c a) (a : Fin m) : c a / c a = 1 :=
  div_self (hcp a).ne'

private def IsScaledCloseOnRowsBelow (c : Fin m → ℝ) (A : ℕ → Matrix (Fin m) (Fin m) M) (B : Matrix (Fin m) (Fin m) M)
    (t : ℕ) (σ : ℕ → ℝ) : Prop :=
  ∀ n (a : Fin m), (a : ℕ) < t → ∀ l,
    ‖(A n * B⁻¹) a l‖ ≤ σ n * (c a / c l) ∧ ‖(B * (A n)⁻¹) a l‖ ≤ σ n * (c a / c l)

variable {c : Fin m → ℝ} {d : Fin m → M} {A : ℕ → Matrix (Fin m) (Fin m) M} {ρ : ℕ → ℝ}

private lemma norm_mul_inv_sub_mul_inv_apply_le (hcp : ∀ a, 0 < c a) (hc : ∀ a, d a ≠ 0) (hA : ∀ n, IsLowerTriangularOver ⊤ d (A n))
    (h1 : ∀ n, 1 ≤ ρ n)
    (hW : ∀ n n' a l, n ≤ n' → ‖(A n * (A n')⁻¹) a l‖ ≤ ρ n * (c a / c l) ∧
      ‖(A n' * (A n)⁻¹) a l‖ ≤ ρ n * (c a / c l))
    (B : Matrix (Fin m) (Fin m) M) (K : ℕ)
    (T : Fin m) (hG : IsScaledCloseOnRowsBelow c A B T (fun n => ρ n ^ K)) (n n' : ℕ) (hn : n ≤ n') (l : Fin m) :
    ‖(A n' * B⁻¹) T l - (A n * B⁻¹) T l‖ ≤ ρ n ^ (K + 1) * (c T / c l) := by
  have hAn : IsLowerTriangular (A n) := (hA n).2.1
  have hAn' : IsLowerTriangular (A n') := (hA n').2.1
  have hdn : ∀ a, A n a a ≠ 0 := fun a => by rw [(hA n).1 a]; exact hc a
  have e : A n' * B⁻¹ = (A n' * (A n)⁻¹) * (A n * B⁻¹) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A n)⁻¹, Matrix.nonsing_inv_mul _ (hAn.isUnit_det hdn),
      Matrix.one_mul]
  have e2 : (A n' * B⁻¹) T l - (A n * B⁻¹) T l =
      ((A n' * (A n)⁻¹ - 1) * (A n * B⁻¹)) T l := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← e, Matrix.sub_apply]
  rw [e2]
  have hGd : (A n' * (A n)⁻¹) T T = 1 :=
    hAn'.mul_inv_apply_diag_eq_one hAn hdn (fun a => by rw [(hA n).1 a, (hA n').1 a]) T
  have hGl : IsLowerTriangular (A n' * (A n)⁻¹) := hAn'.mul (hAn.inv hdn)
  have hpos : 0 ≤ ρ n := le_trans zero_le_one (h1 n)
  have hC : 0 ≤ ρ n ^ (K + 1) * (c T / c l) := mul_nonneg (pow_nonneg hpos _) (div_pos_of_forall_pos hcp T l).le
  refine norm_mul_apply_le T l hC fun k => ?_
  rcases lt_trichotomy k T with hk | hk | hk
  · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hk), sub_zero, norm_mul]
    calc ‖(A n' * (A n)⁻¹) T k‖ * ‖(A n * B⁻¹) k l‖
        ≤ (ρ n * (c T / c k)) * (ρ n ^ K * (c k / c l)) :=
          mul_le_mul ((hW n n' T k hn).2) (hG n k hk l).1 (norm_nonneg _)
            (mul_nonneg hpos (div_pos_of_forall_pos hcp T k).le)
      _ = ρ n ^ (K + 1) * (c T / c k * (c k / c l)) := by rw [pow_succ']; ring
      _ = ρ n ^ (K + 1) * (c T / c l) := by rw [div_mul_div_cancel_of_pos hcp]
  · subst hk; rw [Matrix.sub_apply, hGd, Matrix.one_apply_eq, sub_self, zero_mul, norm_zero]
    exact hC
  · rw [Matrix.sub_apply, hGl T k hk, Matrix.one_apply_ne (ne_of_lt hk), sub_zero, zero_mul,
      norm_zero]
    exact hC

private lemma exists_weighted_center_of_sphericallyComplete (hsph : Desingularization.AbsorbingWords.SphericallyComplete M) (hcp : ∀ a, 0 < c a) (hc : ∀ a, d a ≠ 0)
    (hA : ∀ n, IsLowerTriangularOver ⊤ d (A n)) (h1 : ∀ n, 1 ≤ ρ n)
    (hW : ∀ n n' a l, n ≤ n' → ‖(A n * (A n')⁻¹) a l‖ ≤ ρ n * (c a / c l) ∧
      ‖(A n' * (A n)⁻¹) a l‖ ≤ ρ n * (c a / c l))
    (B : Matrix (Fin m) (Fin m) M) (K : ℕ)
    (T : Fin m) (hG : IsScaledCloseOnRowsBelow c A B T (fun n => ρ n ^ K)) (l : Fin m) :
    ∃ z : M, ∀ n, ‖z - (A n * B⁻¹) T l‖ ≤ ρ n ^ (K + 1) * (c T / c l) := by
  set w : ℕ → M := fun n => (A n * B⁻¹) T l
  have hd : ∀ n n', n ≤ n' → dist (w n') (w n) ≤ ρ n ^ (K + 1) * (c T / c l) := fun n n' hn => by
    rw [dist_eq_norm]; exact norm_mul_inv_sub_mul_inv_apply_le hcp hc hA h1 hW B K T hG n n' hn l
  have hr : ∀ n, 0 ≤ ρ n ^ (K + 1) * (c T / c l) := fun n =>
    mul_nonneg (pow_nonneg (le_trans zero_le_one (h1 n)) _) (div_pos_of_forall_pos hcp T l).le
  obtain ⟨z, hz⟩ := hsph (Set.range fun n => (w n, ρ n ^ (K + 1) * (c T / c l)))
    (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨n', rfl⟩
    rcases le_total n n' with h | h
    · refine ⟨w n', ?_, ?_⟩
      · exact Metric.mem_closedBall.2 (hd n n' h)
      · exact Metric.mem_closedBall.2 (by rw [dist_self]; exact hr n')
    · refine ⟨w n, ?_, ?_⟩
      · exact Metric.mem_closedBall.2 (by rw [dist_self]; exact hr n)
      · exact Metric.mem_closedBall.2 (hd n' n h))
  refine ⟨z, fun n => ?_⟩
  have := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at this
  exact this

private lemma exists_isLowerTriangularOver_succ_row_bound (hsph : Desingularization.AbsorbingWords.SphericallyComplete M) (hcp : ∀ a, 0 < c a) (hc : ∀ a, d a ≠ 0)
    (hA : ∀ n, IsLowerTriangularOver ⊤ d (A n)) (h1 : ∀ n, 1 ≤ ρ n)
    (hW : ∀ n n' a l, n ≤ n' → ‖(A n * (A n')⁻¹) a l‖ ≤ ρ n * (c a / c l) ∧
      ‖(A n' * (A n)⁻¹) a l‖ ≤ ρ n * (c a / c l))
    (B : Matrix (Fin m) (Fin m) M)
    (hB : IsLowerTriangularOver ⊤ d B) (K : ℕ) (T : Fin m) (hG : IsScaledCloseOnRowsBelow c A B T (fun n => ρ n ^ K)) :
    ∃ B', IsLowerTriangularOver ⊤ d B' ∧ IsScaledCloseOnRowsBelow c A B' (T + 1) (fun n => ρ n ^ (2 * K + 1)) := by
  choose z hz using fun l => exists_weighted_center_of_sphericallyComplete hsph hcp hc hA h1 hW B K T hG l
  set y : Fin m → M := fun l => if l < T then z l else 0 with hy
  set N : Matrix (Fin m) (Fin m) M := Matrix.of fun a l => if a = T then y l else 0 with hN
  have hyT : y T = 0 := by simp [hy]
  have hNN : N * N = 0 := by
    ext a l
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [hN, Matrix.of_apply]
    by_cases ha : a = T <;> by_cases hk : k = T <;> simp [ha, hk, hyT]
  have hEinv : (1 + N)⁻¹ = 1 - N := Matrix.inv_eq_right_inv (by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hNN, sub_zero,
      sub_add_cancel])
  have hEl : IsLowerTriangular (1 + N) := by
    intro a l hal
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hal)]
    simp only [hN, Matrix.of_apply, hy]
    by_cases ha : a = T
    · rw [ha] at hal; simp [ha, not_lt.2 hal.le]
    · simp [ha]
  have hEd : ∀ a, (1 + N) a a = 1 := by
    intro a
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    simp only [hN, Matrix.of_apply, hy]
    by_cases ha : a = T
    · simp [ha]
    · simp [ha]
  have hBl : IsLowerTriangular B := hB.2.1
  have hcB : ∀ a, B a a ≠ 0 := fun a => by rw [hB.1 a]; exact hc a
  set B' := (1 + N) * B with hB'
  have hB'l : IsLowerTriangular B' := hEl.mul hBl
  have hB'd : ∀ a, B' a a = d a := fun a => by rw [hB', hEl.mul_apply_diag hBl, hEd, one_mul, hB.1]
  have hcB' : ∀ a, B' a a ≠ 0 := fun a => by rw [hB'd]; exact hc a
  refine ⟨B', ⟨hB'd, hB'l, fun _ _ => Subfield.mem_top _⟩, ?_⟩
  intro n a ha l
  have hAn : IsLowerTriangular (A n) := (hA n).2.1
  have hdn : ∀ a, A n a a ≠ 0 := fun a => by rw [(hA n).1 a]; exact hc a
  have hpos : 0 ≤ ρ n := le_trans zero_le_one (h1 n)
  have hK : ρ n ^ K ≤ ρ n ^ (2 * K + 1) := pow_le_pow_right₀ (h1 n) (by omega)
  have hK1 : ρ n ^ (K + 1) ≤ ρ n ^ (2 * K + 1) := pow_le_pow_right₀ (h1 n) (by omega)
  have h1K : 1 ≤ ρ n ^ (2 * K + 1) := one_le_pow₀ (h1 n)
  have hnn : ∀ a l : Fin m, 0 ≤ ρ n ^ (2 * K + 1) * (c a / c l) := fun a l =>
    mul_nonneg (le_trans zero_le_one h1K) (div_pos_of_forall_pos hcp a l).le
  set X := A n * B⁻¹ with hX
  set Y := B * (A n)⁻¹ with hY
  have hXl : IsLowerTriangular X := hAn.mul (hBl.inv hcB)
  have hXd : X T T = 1 := hAn.mul_inv_apply_diag_eq_one hBl hcB (fun a => by rw [(hA n).1, hB.1]) T
  have eU : A n * B'⁻¹ = X - X * N := by
    rw [hB', Matrix.mul_inv_rev, hEinv, hX, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub,
      Matrix.mul_assoc]
  have eV : B' * (A n)⁻¹ = (1 + N) * Y := by rw [hB', hY, Matrix.mul_assoc]
  have hXN : ∀ a l, (X * N) a l = X a T * y l := by
    intro a l
    rw [Matrix.mul_apply, Finset.sum_eq_single T (fun k _ hk => by simp [hN, hk])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [hN]
  have hNY : ∀ a l, a ≠ T → ((1 + N) * Y) a l = Y a l := by
    intro a l ha
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    simp [hN, ha]
  have hUlow : ∀ a : Fin m, a < T → ∀ l, (A n * B'⁻¹) a l = X a l := by
    intro a ha l
    rw [eU, Matrix.sub_apply, hXN, hXl a T ha, zero_mul, sub_zero]
  have hVlow : ∀ a : Fin m, a < T → ∀ l, (B' * (A n)⁻¹) a l = Y a l := by
    intro a ha l
    rw [eV, hNY a l (ne_of_lt ha)]
  have hUT : ∀ l, l < T → ‖(A n * B'⁻¹) T l‖ ≤ ρ n ^ (K + 1) * (c T / c l) := by
    intro l hl
    rw [eU, Matrix.sub_apply, hXN, hXd, one_mul]
    have : y l = z l := by simp [hy, hl]
    rw [this, ← norm_neg, neg_sub]
    exact hz l n
  have hUT' : ∀ l, ‖(A n * B'⁻¹) T l‖ ≤ ρ n ^ (2 * K + 1) * (c T / c l) := by
    intro l
    rcases lt_trichotomy l T with hl | hl | hl
    · exact (hUT l hl).trans (mul_le_mul_of_nonneg_right hK1 (div_pos_of_forall_pos hcp T l).le)
    · subst hl
      rw [hAn.mul_inv_apply_diag_eq_one hB'l hcB' (fun a => by rw [(hA n).1, hB'd]) l, norm_one, div_self_of_forall_pos hcp,
        mul_one]
      exact h1K
    · rw [(hAn.mul (hB'l.inv hcB')) T l hl, norm_zero]
      exact hnn T l
  rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | ha
  · have ha' : a < T := ha
    rw [hUlow a ha' l, hVlow a ha' l]
    exact ⟨(hG n a ha l).1.trans (mul_le_mul_of_nonneg_right hK (div_pos_of_forall_pos hcp a l).le),
      (hG n a ha l).2.trans (mul_le_mul_of_nonneg_right hK (div_pos_of_forall_pos hcp a l).le)⟩
  · have ha' : a = T := Fin.ext ha
    subst ha'
    refine ⟨hUT' l, ?_⟩
    have hU1 : (A n * B'⁻¹) * (B' * (A n)⁻¹) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc B'⁻¹, Matrix.nonsing_inv_mul _ (hB'l.isUnit_det hcB'),
        Matrix.one_mul, Matrix.mul_nonsing_inv _ (hAn.isUnit_det hdn)]
    have eV2 : B' * (A n)⁻¹ = 1 - (A n * B'⁻¹ - 1) * (B' * (A n)⁻¹) := by
      rw [Matrix.sub_mul, hU1, Matrix.one_mul, sub_sub_cancel]
    rw [eV2, Matrix.sub_apply]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · rw [Matrix.one_apply]; split_ifs with hal
      · subst hal; rw [norm_one, div_self_of_forall_pos hcp, mul_one]; exact h1K
      · rw [norm_zero]; exact hnn a l
    · refine norm_mul_apply_le a l (hnn a l) fun k => ?_
      rcases lt_trichotomy k a with hk | hk | hk
      · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hk), sub_zero, norm_mul,
          hVlow k hk l]
        calc ‖(A n * B'⁻¹) a k‖ * ‖Y k l‖
            ≤ (ρ n ^ (K + 1) * (c a / c k)) * (ρ n ^ K * (c k / c l)) :=
              mul_le_mul (hUT k hk) (hG n k hk l).2 (norm_nonneg _)
                (mul_nonneg (pow_nonneg hpos _) (div_pos_of_forall_pos hcp a k).le)
          _ = ρ n ^ (2 * K + 1) * (c a / c k * (c k / c l)) := by
              rw [show 2 * K + 1 = (K + 1) + K by ring, pow_add]; ring
          _ = ρ n ^ (2 * K + 1) * (c a / c l) := by rw [div_mul_div_cancel_of_pos hcp]
      · rw [hk]
        rw [Matrix.sub_apply, hAn.mul_inv_apply_diag_eq_one hB'l hcB' (fun b => by rw [(hA n).1, hB'd]) a,
          Matrix.one_apply_eq, sub_self, zero_mul, norm_zero]
        exact hnn a l
      · rw [Matrix.sub_apply, (hAn.mul (hB'l.inv hcB')) a k hk, Matrix.one_apply_ne (ne_of_lt hk),
          sub_zero, zero_mul, norm_zero]
        exact hnn a l

private lemma exists_isLowerTriangularOver_rows_bound (hsph : Desingularization.AbsorbingWords.SphericallyComplete M) (hcp : ∀ a, 0 < c a) (hc : ∀ a, d a ≠ 0)
    (hA : ∀ n, IsLowerTriangularOver ⊤ d (A n)) (h1 : ∀ n, 1 ≤ ρ n)
    (hW : ∀ n n' a l, n ≤ n' → ‖(A n * (A n')⁻¹) a l‖ ≤ ρ n * (c a / c l) ∧
      ‖(A n' * (A n)⁻¹) a l‖ ≤ ρ n * (c a / c l)) :
    ∀ t, t ≤ m → ∃ (B : Matrix (Fin m) (Fin m) M) (K : ℕ), IsLowerTriangularOver ⊤ d B ∧
      IsScaledCloseOnRowsBelow c A B t (fun n => ρ n ^ K)
  | 0, _ => ⟨Matrix.diagonal d, 0, ⟨fun a => Matrix.diagonal_apply_eq d a,
      fun _ _ h => Matrix.diagonal_apply_ne d (ne_of_lt h), fun _ _ => Subfield.mem_top _⟩,
      fun _ _ ha => absurd ha (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
    obtain ⟨B, K, hB, hG⟩ := exists_isLowerTriangularOver_rows_bound hsph hcp hc hA h1 hW t (by omega)
    obtain ⟨B', hB', hG'⟩ := exists_isLowerTriangularOver_succ_row_bound hsph hcp hc hA h1 hW B hB K ⟨t, by omega⟩ hG
    exact ⟨B', 2 * K + 1, hB', hG'⟩

end

theorem weightedFrameLimitExists : WeightedFrameLimitExists.{u} := by
  intro M _ _ m c d A ρ hsph hcp hd hA hanti h1 hlim hW
  obtain ⟨B, K, hB, hG⟩ := exists_isLowerTriangularOver_rows_bound hsph hcp hd hA h1 hW m le_rfl
  refine ⟨B, hB, fun r hr => ?_⟩
  have hmono : ∀ n, ρ n ^ K ≤ r → ∀ a l, ‖(A n * B⁻¹) a l‖ ≤ r * (c a / c l) ∧
      ‖(B * (A n)⁻¹) a l‖ ≤ r * (c a / c l) := fun n hn a l =>
    ⟨(hG n a a.2 l).1.trans (mul_le_mul_of_nonneg_right hn (div_pos_of_forall_pos hcp a l).le),
      (hG n a a.2 l).2.trans (mul_le_mul_of_nonneg_right hn (div_pos_of_forall_pos hcp a l).le)⟩
  rcases Nat.eq_zero_or_pos K with hK | hK
  · exact ⟨0, fun n _ => hmono n (by rw [hK, pow_zero]; exact hr.le)⟩
  · set s := r ^ ((K : ℝ)⁻¹)
    have hs : 1 < s := Real.one_lt_rpow hr (inv_pos.2 (by exact_mod_cast hK))
    obtain ⟨n₀, hn₀⟩ := hlim s hs
    refine ⟨n₀, fun n hn => hmono n ?_⟩
    calc ρ n ^ K ≤ s ^ K :=
          pow_le_pow_left₀ (le_trans zero_le_one (h1 n)) ((hanti hn).trans hn₀) K
      _ = r := Real.rpow_inv_natCast_pow (by linarith) (by omega)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedLowerTriangularApproximation
end

section
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GaussSectionEvaluation

section
variable {NT : Type u} [NormedField NT] (K : Subfield NT) (π : Multiplicative ℝ →* NTˣ)

noncomputable def evalSection : AddMonoidAlgebra K ℝ →+* NT :=
  AddMonoidAlgebra.liftNCRingHom K.subtype ((Units.coeHom NT).comp π) (fun _ _ => Commute.all _ _)

lemma evalSection_single (γ : ℝ) (k : K) :
    evalSection K π (AddMonoidAlgebra.single γ k) = (k : NT) * ((π (Multiplicative.ofAdd γ) : NTˣ) : NT) := by
  simp [evalSection, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.liftNC_single]

lemma evalSection_eq_sum (f : AddMonoidAlgebra K ℝ) (s : Finset ℝ) (hs : f.coeff.support ⊆ s) :
    evalSection K π f = ∑ γ ∈ s, (f.coeff γ : NT) * ((π (Multiplicative.ofAdd γ) : NTˣ) : NT) := by
  conv_lhs => rw [← f.sum_coeff_single]
  rw [map_finsuppSum]
  rw [Finsupp.sum_of_support_subset f.coeff hs _ (fun γ _ => by simp [evalSection_single])]
  exact Finset.sum_congr rfl fun γ _ => evalSection_single K π γ (f.coeff γ)

lemma exists_eq_evalSection_div_of_mem_sup (x : NT)
    (hx : x ∈ K ⊔ Subfield.closure (Set.range fun a => ((π a : NTˣ) : NT))) :
    ∃ f g : AddMonoidAlgebra K ℝ, x = evalSection K π f / evalSection K π g := by
  have hL : K ⊔ Subfield.closure (Set.range fun a => ((π a : NTˣ) : NT)) =
      Subfield.closure ((K : Set NT) ∪ Set.range fun a => ((π a : NTˣ) : NT)) := by
    rw [Subfield.closure_union, Subfield.closure_eq]
  rw [hL, Subfield.mem_closure_iff] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  have hle : Subring.closure ((K : Set NT) ∪ Set.range fun a => ((π a : NTˣ) : NT)) ≤ (evalSection K π).range := by
    rw [Subring.closure_le]
    rintro w (hw | ⟨a, rfl⟩)
    · refine ⟨AddMonoidAlgebra.single 0 ⟨w, hw⟩, ?_⟩
      rw [evalSection_single]; simp
    · refine ⟨AddMonoidAlgebra.single (Multiplicative.toAdd a) 1, ?_⟩
      rw [evalSection_single]; simp
  obtain ⟨f, rfl⟩ := hle hy
  obtain ⟨g, rfl⟩ := hle hz
  exact ⟨f, g, rfl⟩
end

lemma norm_sum_mul_eq_iSup_of_isGaussSection {NT : Type u} [NormedField NT] {N : Subfield NT} {π : Multiplicative ℝ →* NTˣ}
    (hG : IsGaussSection N π) (s : Finset ℝ) (F : ℝ → NT) (hF : ∀ γ, F γ ∈ N) :
    ‖∑ γ ∈ s, F γ * ((π (Multiplicative.ofAdd γ) : NTˣ) : NT)‖ =
      ⨆ i : Fin s.card, ‖F (s.equivFin.symm i)‖ * Real.exp (s.equivFin.symm i) := by
  have e : ∑ γ ∈ s, F γ * ((π (Multiplicative.ofAdd γ) : NTˣ) : NT) =
      ∑ i : Fin s.card, F (s.equivFin.symm i) *
        ((π (Multiplicative.ofAdd (s.equivFin.symm i : ℝ)) : NTˣ) : NT) := by
    rw [← Finset.sum_coe_sort s]
    exact (Equiv.sum_comp s.equivFin.symm (fun x : s => F x * ((π (Multiplicative.ofAdd (x : ℝ)) : NTˣ) : NT))).symm
  rw [e]
  exact hG s.card (fun i => ⟨F (s.equivFin.symm i), hF _⟩) (fun i => (s.equivFin.symm i : ℝ))
    (fun i j h => s.equivFin.symm.injective (Subtype.ext h))

theorem distToSubfieldLeSectionClosureCompositum : DistToSubfieldLeSectionClosureCompositum.{u} := by
  intro NT _ _ N K π hKN hπ hG a ha c hc δ hδ
  by_contra hcon
  push_neg at hcon
  set D := ‖a - c‖ + δ with hD
  have hD0 : 0 < D := by positivity
  have hall : ∀ x ∈ K ⊔ Subfield.closure (Set.range fun a => ((π a : NTˣ) : NT)), D ≤ ‖a - x‖ := by
    intro x hx
    obtain ⟨f, g, rfl⟩ := exists_eq_evalSection_div_of_mem_sup K π x hx
    by_cases hg : evalSection K π g = 0
    · rw [hg, div_zero]; simpa using hcon 0 K.zero_mem
    set s := f.coeff.support ∪ g.coeff.support
    have hf := evalSection_eq_sum K π f s Finset.subset_union_left
    have hg' := evalSection_eq_sum K π g s Finset.subset_union_right
    have hsub : a * evalSection K π g - evalSection K π f =
        ∑ γ ∈ s, (a * (g.coeff γ : NT) - (f.coeff γ : NT)) * ((π (Multiplicative.ofAdd γ) : NTˣ) : NT) := by
      rw [hf, hg', Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun γ _ => by ring
    have h1 := norm_sum_mul_eq_iSup_of_isGaussSection hG s (fun γ => a * (g.coeff γ : NT) - (f.coeff γ : NT))
      (fun γ => N.sub_mem (N.mul_mem ha (hKN (g.coeff γ).2)) (hKN (f.coeff γ).2))
    have h2 := norm_sum_mul_eq_iSup_of_isGaussSection hG s (fun γ => (g.coeff γ : NT)) (fun γ => hKN (g.coeff γ).2)
    have key : D * ‖evalSection K π g‖ ≤ ‖a * evalSection K π g - evalSection K π f‖ := by
      rw [hsub, h1, hg', h2, Real.mul_iSup_of_nonneg hD0.le]
      refine ciSup_mono (Set.finite_range _).bddAbove fun i => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      set γ := (s.equivFin.symm i : ℝ)
      by_cases h0 : (g.coeff γ : NT) = 0
      · rw [h0, norm_zero, mul_zero]; exact norm_nonneg _
      · have hq : (f.coeff γ : NT) / (g.coeff γ : NT) ∈ K := K.div_mem (f.coeff γ).2 (g.coeff γ).2
        have := hcon _ hq
        have e3 : a * (g.coeff γ : NT) - (f.coeff γ : NT) =
            (g.coeff γ : NT) * (a - (f.coeff γ : NT) / (g.coeff γ : NT)) := by
          field_simp
        rw [e3, norm_mul, mul_comm D]
        exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
    have hpos : 0 < ‖evalSection K π g‖ := norm_pos_iff.2 hg
    have e4 : a - evalSection K π f / evalSection K π g = (a * evalSection K π g - evalSection K π f) / evalSection K π g := by
      field_simp
    rw [e4, norm_div, le_div_iff₀ hpos]
    exact key
  have hcl : closure ((K ⊔ Subfield.closure (Set.range fun a => ((π a : NTˣ) : NT)) : Subfield NT) : Set NT)
      ⊆ {x | D ≤ ‖a - x‖} :=
    closure_minimal (fun x hx => hall x hx) (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
  have := hcl hc
  simp only [Set.mem_setOf_eq] at this
  linarith

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GaussSectionEvaluation
end

section
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LowerTriangularApproximation

def HasPairApproximation {N : Type u} [NormedField N] (K : Subfield N) : Prop :=
  ∀ (a : N) (r r' : ℝ), 0 ≤ r → r < r' → ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => ‖ι₁ a - ι₂ a‖ ≤ r) →
    ∃ c ∈ K, ‖a - c‖ ≤ r'

section
variable {m : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {c : Fin m → ℝ}

private lemma div_mul_div_cancel_of_pos (hcp : ∀ a, 0 < c a) (a k l : Fin m) : c a / c k * (c k / c l) = c a / c l := by
  rw [div_mul_div_comm, mul_comm (c a) (c k), mul_div_mul_left _ _ (hcp k).ne']

private lemma div_pos_of_forall_pos (hcp : ∀ a, 0 < c a) (a l : Fin m) : 0 < c a / c l := div_pos (hcp a) (hcp l)

private lemma div_self_of_forall_pos (hcp : ∀ a, 0 < c a) (a : Fin m) : c a / c a = 1 := div_self (hcp a).ne'

private lemma norm_mul_inv_sub_mul_inv_apply_le (hcp : ∀ a, 0 < c a) {P₁ P₂ Q : Matrix (Fin m) (Fin m) E} (h1 : IsLowerTriangular P₁) (h2 : IsLowerTriangular P₂)
    (hd2 : ∀ a, P₂ a a ≠ 0) (hd : ∀ a, P₁ a a = P₂ a a) (T : Fin m) {κ σ : ℝ} (hκ : 0 ≤ κ)
    (hσ : 0 ≤ σ) (hG : ∀ k, k < T → ‖(P₁ * P₂⁻¹) T k‖ ≤ κ * (c T / c k))
    (hR : ∀ k, k < T → ∀ l, ‖(P₂ * Q⁻¹) k l‖ ≤ σ * (c k / c l)) (l : Fin m) :
    ‖(P₁ * Q⁻¹) T l - (P₂ * Q⁻¹) T l‖ ≤ κ * σ * (c T / c l) := by
  have e : P₁ * Q⁻¹ = (P₁ * P₂⁻¹) * (P₂ * Q⁻¹) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P₂⁻¹, Matrix.nonsing_inv_mul _ (h2.isUnit_det hd2),
      Matrix.one_mul]
  have e2 : (P₁ * Q⁻¹) T l - (P₂ * Q⁻¹) T l = ((P₁ * P₂⁻¹ - 1) * (P₂ * Q⁻¹)) T l := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← e, Matrix.sub_apply]
  rw [e2]
  have hGd : (P₁ * P₂⁻¹) T T = 1 := h1.mul_inv_apply_diag_eq_one h2 hd2 hd T
  have hGl : IsLowerTriangular (P₁ * P₂⁻¹) := h1.mul (h2.inv hd2)
  have hC : 0 ≤ κ * σ * (c T / c l) := mul_nonneg (mul_nonneg hκ hσ) (div_pos_of_forall_pos hcp T l).le
  refine norm_mul_apply_le T l hC fun k => ?_
  rcases lt_trichotomy k T with hk | hk | hk
  · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hk), sub_zero, norm_mul]
    calc ‖(P₁ * P₂⁻¹) T k‖ * ‖(P₂ * Q⁻¹) k l‖ ≤ (κ * (c T / c k)) * (σ * (c k / c l)) :=
          mul_le_mul (hG k hk) (hR k hk l) (norm_nonneg _) (mul_nonneg hκ (div_pos_of_forall_pos hcp T k).le)
      _ = κ * σ * (c T / c k * (c k / c l)) := by ring
      _ = κ * σ * (c T / c l) := by rw [div_mul_div_cancel_of_pos hcp]
  · rw [hk, Matrix.sub_apply, hGd, Matrix.one_apply_eq, sub_self, zero_mul, norm_zero]
    exact hC
  · rw [Matrix.sub_apply, hGl T k hk, Matrix.one_apply_ne (ne_of_lt hk), sub_zero, zero_mul,
      norm_zero]
    exact hC

private lemma norm_mul_inv_addRowCombination_le (hcp : ∀ a, 0 < c a) {A B : Matrix (Fin m) (Fin m) E} (hAl : IsLowerTriangular A) (hBl : IsLowerTriangular B)
    (hcB : ∀ a, B a a ≠ 0) (hd : ∀ a, A a a = B a a) (T : Fin m) (y : Fin m → E)
    (hy : ∀ l, T ≤ l → y l = 0) {σ τ : ℝ} (hσ : 1 ≤ σ) (hτ : 1 ≤ τ)
    (hG : ∀ a : Fin m, a < T → ∀ l, ‖(A * B⁻¹) a l‖ ≤ σ * (c a / c l) ∧ ‖(B * A⁻¹) a l‖ ≤ σ * (c a / c l))
    (hT : ∀ l, l < T → ‖(A * B⁻¹) T l - y l‖ ≤ τ * (c T / c l)) :
    IsLowerTriangular (addRowCombination T y B) ∧ (∀ a, addRowCombination T y B a a = B a a) ∧
    ∀ a : Fin m, a ≤ T → ∀ l,
      ‖(A * (addRowCombination T y B)⁻¹) a l‖ ≤ τ * σ * (c a / c l) ∧ ‖(addRowCombination T y B * A⁻¹) a l‖ ≤ τ * σ * (c a / c l) := by
  set N : Matrix (Fin m) (Fin m) E := Matrix.of fun a l => if a = T then y l else 0 with hN
  have hyT : y T = 0 := hy T le_rfl
  have hNN : N * N = 0 := by
    ext a l
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [hN, Matrix.of_apply]
    by_cases ha : a = T <;> by_cases hk : k = T <;> simp [ha, hk, hyT]
  have hEinv : (1 + N)⁻¹ = 1 - N := Matrix.inv_eq_right_inv (by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hNN, sub_zero,
      sub_add_cancel])
  have hEl : IsLowerTriangular (1 + N) := by
    intro a l hal
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hal)]
    simp only [hN, Matrix.of_apply]
    by_cases ha : a = T
    · rw [ha] at hal; simp [ha, hy l hal.le]
    · simp [ha]
  have hEd : ∀ a, (1 + N) a a = 1 := by
    intro a
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    simp only [hN, Matrix.of_apply]
    by_cases ha : a = T
    · simp [ha, hyT]
    · simp [ha]
  have hB' : addRowCombination T y B = (1 + N) * B := rfl
  rw [hB']
  set B' := (1 + N) * B with hB'def
  have hB'l : IsLowerTriangular B' := hEl.mul hBl
  have hB'd : ∀ a, B' a a = B a a := fun a => by rw [hB'def, hEl.mul_apply_diag hBl, hEd, one_mul]
  have hcB' : ∀ a, B' a a ≠ 0 := fun a => by rw [hB'd]; exact hcB a
  refine ⟨hB'l, hB'd, ?_⟩
  intro a ha l
  have hdn : ∀ a, A a a ≠ 0 := fun a => by rw [hd a]; exact hcB a
  have hpos : 0 ≤ σ := le_trans zero_le_one hσ
  have hτ0 : 0 ≤ τ := le_trans zero_le_one hτ
  have hK : σ ≤ τ * σ := le_mul_of_one_le_left hpos hτ
  have hK1 : τ ≤ τ * σ := le_mul_of_one_le_right hτ0 hσ
  have h1K : 1 ≤ τ * σ := le_trans hτ hK1
  have hw : ∀ a l, 0 ≤ c a / c l := fun a l => (div_pos_of_forall_pos hcp a l).le
  set X := A * B⁻¹ with hX
  set Y := B * A⁻¹ with hY
  have hXd : X T T = 1 := hAl.mul_inv_apply_diag_eq_one hBl hcB hd T
  have eU : A * B'⁻¹ = X - X * N := by
    rw [hB'def, Matrix.mul_inv_rev, hEinv, hX, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub,
      Matrix.mul_assoc]
  have hXl : IsLowerTriangular X := hAl.mul (hBl.inv hcB)
  have eV : B' * A⁻¹ = (1 + N) * Y := by rw [hB'def, hY, Matrix.mul_assoc]
  have hXN : ∀ a l, (X * N) a l = X a T * y l := by
    intro a l
    rw [Matrix.mul_apply, Finset.sum_eq_single T (fun k _ hk => by simp [hN, hk])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [hN]
  have hNY : ∀ a l, a ≠ T → ((1 + N) * Y) a l = Y a l := by
    intro a l ha
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    simp [hN, ha]
  have hUlow : ∀ a : Fin m, a < T → ∀ l, (A * B'⁻¹) a l = X a l := by
    intro a ha l
    rw [eU, Matrix.sub_apply, hXN, hXl a T ha, zero_mul, sub_zero]
  have hVlow : ∀ a : Fin m, a < T → ∀ l, (B' * A⁻¹) a l = Y a l := by
    intro a ha l
    rw [eV, hNY a l (ne_of_lt ha)]
  have hUT : ∀ l, l < T → ‖(A * B'⁻¹) T l‖ ≤ τ * (c T / c l) := by
    intro l hl
    rw [eU, Matrix.sub_apply, hXN, hXd, one_mul]
    exact hT l hl
  have hUT' : ∀ l, ‖(A * B'⁻¹) T l‖ ≤ τ * σ * (c T / c l) := by
    intro l
    rcases lt_trichotomy l T with hl | hl | hl
    · exact (hUT l hl).trans (mul_le_mul_of_nonneg_right hK1 (hw T l))
    · rw [hl, hAl.mul_inv_apply_diag_eq_one hB'l hcB' (fun a => by rw [hd, hB'd]) T, norm_one, div_self_of_forall_pos hcp, mul_one]
      exact h1K
    · rw [(hAl.mul (hB'l.inv hcB')) T l hl, norm_zero]
      exact mul_nonneg (le_trans zero_le_one h1K) (hw T l)
  rcases lt_or_eq_of_le ha with ha | ha
  · rw [hUlow a ha l, hVlow a ha l]
    exact ⟨(hG a ha l).1.trans (mul_le_mul_of_nonneg_right hK (hw a l)),
      (hG a ha l).2.trans (mul_le_mul_of_nonneg_right hK (hw a l))⟩
  · rw [ha]
    refine ⟨hUT' l, ?_⟩
    have hU1 : (A * B'⁻¹) * (B' * A⁻¹) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc B'⁻¹, Matrix.nonsing_inv_mul _ (hB'l.isUnit_det hcB'),
        Matrix.one_mul, Matrix.mul_nonsing_inv _ (hAl.isUnit_det hdn)]
    have eV2 : B' * A⁻¹ = 1 - (A * B'⁻¹ - 1) * (B' * A⁻¹) := by
      rw [Matrix.sub_mul, hU1, Matrix.one_mul, sub_sub_cancel]
    have hC : 0 ≤ τ * σ * (c T / c l) := mul_nonneg (le_trans zero_le_one h1K) (hw T l)
    rw [eV2, Matrix.sub_apply]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · rw [Matrix.one_apply]; split_ifs with h
      · rw [norm_one, h, div_self_of_forall_pos hcp, mul_one]; exact h1K
      · rw [norm_zero]; exact hC
    · refine norm_mul_apply_le T l hC fun k => ?_
      rcases lt_trichotomy k T with hk | hk | hk
      · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hk), sub_zero, norm_mul,
          hVlow k hk l]
        calc ‖(A * B'⁻¹) T k‖ * ‖Y k l‖ ≤ (τ * (c T / c k)) * (σ * (c k / c l)) :=
              mul_le_mul (hUT k hk) (hG k hk l).2 (norm_nonneg _) (mul_nonneg hτ0 (hw T k))
          _ = τ * σ * (c T / c k * (c k / c l)) := by ring
          _ = τ * σ * (c T / c l) := by rw [div_mul_div_cancel_of_pos hcp]
      · rw [hk, Matrix.sub_apply, hAl.mul_inv_apply_diag_eq_one hB'l hcB' (fun b => by rw [hd, hB'd]) T,
          Matrix.one_apply_eq, sub_self, zero_mul, norm_zero]
        exact hC
      · rw [Matrix.sub_apply, (hAl.mul (hB'l.inv hcB')) T k hk,
          Matrix.one_apply_ne (ne_of_lt hk), sub_zero, zero_mul, norm_zero]
        exact hC

end

section
variable {N : Type u} [NormedField N] [IsUltrametricDist N] {m : ℕ} {c : Fin m → ℝ}

private lemma isLowerTriangular_map {Ω : Type u} [Field Ω] (ι : N →+* Ω) {X : Matrix (Fin m) (Fin m) N} (h : IsLowerTriangular X) :
    IsLowerTriangular (X.map ι) := fun a l hal => by rw [Matrix.map_apply, h a l hal, map_zero]

private lemma forallIsometricEmbeddingPairs_norm_sub_mul_inv_le (hcp : ∀ a, 0 < c a) (K : Subfield N) (M B : Matrix (Fin m) (Fin m) N) (hMl : IsLowerTriangular M)
    (hMd : ∀ a, M a a ∈ K ∧ M a a ≠ 0) (hBl : IsLowerTriangular B) (hBK : ∀ a l, B a l ∈ K)
    (hdB : ∀ a, B a a = M a a)
    (hW : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => ∀ a l, ‖(M.map ι₁ * (M.map ι₂)⁻¹) a l‖ ≤ c a / c l)) (T : Fin m)
    {σ : ℝ} (hσ : 0 ≤ σ) (hG : ∀ k, k < T → ∀ l, ‖(M * B⁻¹) k l‖ ≤ σ * (c k / c l)) (l : Fin m) :
    ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => ‖ι₁ ((M * B⁻¹) T l) - ι₂ ((M * B⁻¹) T l)‖ ≤ σ * (c T / c l)) := by
  intro Ω _ _ ι₁ ι₂ hι hK
  have hcM : ∀ a, M a a ≠ 0 := fun a => (hMd a).2
  have hcB : ∀ a, B a a ≠ 0 := fun a => by rw [hdB]; exact hcM a
  have hBu := hBl.isUnit_det hcB
  have hBB : B.map ι₁ = B.map ι₂ := by
    ext a l; rw [Matrix.map_apply, Matrix.map_apply, hK _ (hBK a l)]
  have e : ∀ ι : N →+* Ω, ι ((M * B⁻¹) T l) = (M.map ι * (B.map ι)⁻¹) T l := by
    intro ι
    rw [inv_map_eq_map_inv ι B hBu, ← Matrix.map_mul, Matrix.map_apply]
  rw [e ι₁, e ι₂, hBB]
  have h := norm_mul_inv_sub_mul_inv_apply_le hcp (P₁ := M.map ι₁) (P₂ := M.map ι₂) (Q := B.map ι₂) (isLowerTriangular_map ι₁ hMl)
    (isLowerTriangular_map ι₂ hMl) (fun a => by rw [Matrix.map_apply]; exact (map_ne_zero ι₂).2 (hcM a))
    (fun a => by rw [Matrix.map_apply, Matrix.map_apply, hK _ (hMd a).1]) T zero_le_one hσ
    (fun k _ => by rw [one_mul]; exact hW Ω ι₁ ι₂ hι hK T k)
    (fun k hk l' => by
      rw [inv_map_eq_map_inv ι₂ B hBu, ← Matrix.map_mul, Matrix.map_apply, (hι _).2]
      exact hG k hk l') l
  rwa [one_mul] at h

private lemma exists_lowerTriangular_approx_succ_row (hcp : ∀ a, 0 < c a) (K : Subfield N) (hA : HasPairApproximation K) (M : Matrix (Fin m) (Fin m) N)
    (hMl : IsLowerTriangular M) (hMd : ∀ a, M a a ∈ K ∧ M a a ≠ 0)
    (hW : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => ∀ a l, ‖(M.map ι₁ * (M.map ι₂)⁻¹) a l‖ ≤ c a / c l))
    {δ : ℝ} (hδ : 1 < δ)
    (B : Matrix (Fin m) (Fin m) N) (hBl : IsLowerTriangular B) (hBK : ∀ a l, B a l ∈ K)
    (hdB : ∀ a, B a a = M a a) (k : ℕ) (T : Fin m)
    (hG : ∀ a : Fin m, a < T → ∀ l, ‖(M * B⁻¹) a l‖ ≤ δ ^ k * (c a / c l) ∧ ‖(B * M⁻¹) a l‖ ≤ δ ^ k * (c a / c l)) :
    ∃ B' : Matrix (Fin m) (Fin m) N, IsLowerTriangular B' ∧ (∀ a l, B' a l ∈ K) ∧ (∀ a, B' a a = M a a) ∧
      ∀ a : Fin m, a ≤ T → ∀ l,
        ‖(M * B'⁻¹) a l‖ ≤ δ ^ (2 * k + 1) * (c a / c l) ∧ ‖(B' * M⁻¹) a l‖ ≤ δ ^ (2 * k + 1) * (c a / c l) := by
  have hδ0 : 0 ≤ δ := le_trans zero_le_one hδ.le
  have hex : ∀ l : Fin m, ∃ y ∈ K, ‖(M * B⁻¹) T l - y‖ ≤ δ ^ (k + 1) * (c T / c l) := fun l =>
    hA _ (δ ^ k * (c T / c l)) (δ ^ (k + 1) * (c T / c l)) (mul_nonneg (pow_nonneg hδ0 _) (div_pos_of_forall_pos hcp T l).le)
      (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hδ (Nat.lt_succ_self k)) (div_pos_of_forall_pos hcp T l))
      (forallIsometricEmbeddingPairs_norm_sub_mul_inv_le hcp K M B hMl hMd hBl hBK hdB hW T (pow_nonneg hδ0 _) (fun a ha l => (hG a ha l).1) l)
  choose y hyK hy using hex
  set y' : Fin m → N := fun l => if l < T then y l else 0 with hy'
  have hcB : ∀ a, B a a ≠ 0 := fun a => by rw [hdB]; exact (hMd a).2
  obtain ⟨hl, hdiag, hbd⟩ := norm_mul_inv_addRowCombination_le hcp (A := M) (B := B) hMl hBl hcB (fun a => (hdB a).symm) T y'
    (fun l hl => by simp [hy', not_lt.2 hl]) (one_le_pow₀ hδ.le) (one_le_pow₀ hδ.le) hG
    (fun l hl => by simp only [hy', if_pos hl]; exact hy l)
  refine ⟨addRowCombination T y' B, hl, ?_, fun a => by rw [hdiag, hdB], ?_⟩
  · refine mul_apply_mem_of_forall_mem K (fun a l => ?_) hBK
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    refine Subfield.add_mem _ ?_ ?_
    · split_ifs <;> simp [Subfield.one_mem, Subfield.zero_mem]
    · simp only [hy']; split_ifs <;> simp [hyK, Subfield.zero_mem]
  · intro a ha l
    have := hbd a ha l
    rwa [← pow_add, show k + 1 + k = 2 * k + 1 by ring] at this

private lemma exists_lowerTriangular_approx_rows (hcp : ∀ a, 0 < c a) (K : Subfield N) (hA : HasPairApproximation K) (M : Matrix (Fin m) (Fin m) N)
    (hMl : IsLowerTriangular M) (hMd : ∀ a, M a a ∈ K ∧ M a a ≠ 0)
    (hW : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => ∀ a l, ‖(M.map ι₁ * (M.map ι₂)⁻¹) a l‖ ≤ c a / c l))
    {δ : ℝ} (hδ : 1 < δ) :
    ∀ t, t ≤ m → ∃ (B : Matrix (Fin m) (Fin m) N) (k : ℕ), IsLowerTriangular B ∧ (∀ a l, B a l ∈ K) ∧
      (∀ a, B a a = M a a) ∧ k < 2 ^ t ∧
      ∀ a : Fin m, (a : ℕ) < t → ∀ l, ‖(M * B⁻¹) a l‖ ≤ δ ^ k * (c a / c l) ∧
        ‖(B * M⁻¹) a l‖ ≤ δ ^ k * (c a / c l)
  | 0, _ => by
    refine ⟨Matrix.diagonal fun a => M a a, 0, fun a l h => Matrix.diagonal_apply_ne _ (ne_of_lt h),
      fun a l => ?_, fun a => Matrix.diagonal_apply_eq _ a, by norm_num,
      fun _ ha => absurd ha (Nat.not_lt_zero _)⟩
    by_cases h : a = l
    · subst h; rw [Matrix.diagonal_apply_eq]; exact (hMd a).1
    · rw [Matrix.diagonal_apply_ne _ h]; exact K.zero_mem
  | t + 1, ht => by
    obtain ⟨B, k, hBl, hBK, hdB, hk, hG⟩ := exists_lowerTriangular_approx_rows hcp K hA M hMl hMd hW hδ t (by omega)
    obtain ⟨B', h1, h2, h3, h4⟩ := exists_lowerTriangular_approx_succ_row hcp K hA M hMl hMd hW hδ B hBl hBK hdB k
      ⟨t, by omega⟩ (fun a ha l => hG a ha l)
    refine ⟨B', 2 * k + 1, h1, h2, h3, by rw [pow_succ]; omega,
      fun a ha l => h4 a (Nat.lt_succ_iff.1 ha) l⟩

theorem exists_unitriangular_approx_of_hasPairApproximation (K : Subfield N) (hA : HasPairApproximation K) (c : Fin m → ℝ) (mm : Matrix (Fin m) (Fin m) N)
    (hcp : ∀ a, 0 < c a) (hd : ∀ a, mm a a = 1) (hup : ∀ a l, a < l → mm a l = 0)
    (hW : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => ∀ a l, ‖(mm.map ι₁ * (mm.map ι₂)⁻¹) a l‖ ≤ c a / c l))
    (ρ₁ : ℝ) (hρ : 1 < ρ₁) : ∃ mm₁ : Matrix (Fin m) (Fin m) N, (∀ a l, mm₁ a l ∈ K) ∧ (∀ a, mm₁ a a = 1) ∧
      (∀ a l, a < l → mm₁ a l = 0) ∧
      ∀ a l, ‖(mm₁ * mm⁻¹) a l‖ ≤ ρ₁ * (c a / c l) ∧ ‖(mm * mm₁⁻¹) a l‖ ≤ ρ₁ * (c a / c l) := by
  set δ := ρ₁ ^ (((2 ^ m : ℕ) : ℝ)⁻¹)
  have hδ : 1 < δ := Real.one_lt_rpow hρ (inv_pos.2 (by positivity))
  have hMd : ∀ a, mm a a ∈ K ∧ mm a a ≠ 0 := fun a => by rw [hd a]; exact ⟨K.one_mem, one_ne_zero⟩
  obtain ⟨B, k, hBl, hBK, hdB, hk, hG⟩ := exists_lowerTriangular_approx_rows hcp K hA mm hup hMd hW hδ m le_rfl
  refine ⟨B, hBK, fun a => by rw [hdB, hd], hBl, fun a l => ?_⟩
  have hle : δ ^ k ≤ ρ₁ := by
    calc δ ^ k ≤ δ ^ (2 ^ m) := pow_le_pow_right₀ hδ.le hk.le
      _ = ρ₁ := Real.rpow_inv_natCast_pow (by linarith) (by positivity)
  have hw : 0 ≤ c a / c l := (div_pos_of_forall_pos hcp a l).le
  exact ⟨(hG a a.2 l).2.trans (mul_le_mul_of_nonneg_right hle hw),
    (hG a a.2 l).1.trans (mul_le_mul_of_nonneg_right hle hw)⟩

theorem mem_of_hasPairApproximation_of_isClosed (K : Subfield N) (hA : HasPairApproximation K) (hcl : IsClosed (K : Set N)) (a : N)
    (h : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => ι₁ a = ι₂ a)) : a ∈ K := by
  have h0 : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => ‖ι₁ a - ι₂ a‖ ≤ 0) := fun Ω _ _ ι₁ ι₂ hι hK => by
    show ‖ι₁ a - ι₂ a‖ ≤ 0
    rw [h Ω ι₁ ι₂ hι hK, sub_self, norm_zero]
  have hmem : a ∈ closure (K : Set N) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b, hb, hab⟩ := hA a 0 (ε / 2) le_rfl (by positivity) h0
    exact ⟨b, hb, by rw [dist_eq_norm]; linarith⟩
  rw [hcl.closure_eq] at hmem
  exact hmem

end
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LowerTriangularApproximation
end

section
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange
namespace PBasisIsometryMap

lemma isPBasis_map_of_bijective {p n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Bijective f) {t : Fin n → R} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => f (t i)) := by
  intro g
  obtain ⟨x, rfl⟩ := hf.2 g
  obtain ⟨a, ha, hu⟩ := h x
  refine ⟨fun I => f (a I), ?_, ?_⟩
  · show f x = _
    rw [ha, map_sum]; simp [map_mul, map_prod, map_pow]
  · intro b hb
    choose b' hb' using fun I => hf.2 (b I)
    have e : f x = f (∑ I, (∏ i, t i ^ (I i : ℕ)) * b' I ^ p) := by
      rw [hb, map_sum]; simp [map_mul, map_prod, map_pow, hb']
    have := hu b' (hf.1 e)
    funext I; rw [← hb' I, this]

lemma ne_zero_of_isPBasis {p n : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [Nontrivial R] {t : Fin n → R}
    (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (i : Fin n) : t i ≠ 0 := by
  intro h0
  set I₀ : Fin n → Fin p := Function.update (fun _ => ⟨0, hp.out.pos⟩) i ⟨1, hp.out.one_lt⟩
  set b : (Fin n → Fin p) → R := fun I => if I = I₀ then 1 else 0
  have hb : (0 : R) = ∑ I, (∏ j, t j ^ (I j : ℕ)) * b I ^ p := by
    rw [Finset.sum_eq_single I₀ (fun I _ hI => by simp [b, hI, zero_pow hp.out.ne_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [I₀, h0]), zero_mul]
  have hz : (0 : R) = ∑ I : Fin n → Fin p, (∏ j, t j ^ (I j : ℕ)) * (fun _ => (0 : R)) I ^ p := by
    simp [zero_pow hp.out.ne_zero]
  have := (h 0).unique hb hz
  have h1 := congrFun this I₀
  simp [b] at h1

lemma map_monomial {p n : ℕ} {A B : Type*} [Field A] [Field B] (g : A →+* B) (u : Fin n → A) (J : Fin n → Fin p) :
    g (monomial p u J) = monomial p (fun i => g (u i)) J := by
  simp [monomial, map_prod, map_pow]

lemma norm_monomial_mul_pow_le_norm_sum_map_of_isometry {p n : ℕ} {N NT : Type*} [NormedField N] [NormedField NT] (ι : N →+* NT)
    (hιn : ∀ x, ‖ι x‖ = ‖x‖) (u : Fin n → N)
    (hort : ∀ (a : (Fin n → Fin p) → N) (J : Fin n → Fin p),
      ‖monomial p u J‖ * ‖a J‖ ^ p ≤ ‖∑ I, monomial p u I * a I ^ p‖)
    (c : (Fin n → Fin p) → NT) (hc : ∀ I, ∃ x, ι x = c I) (J : Fin n → Fin p) :
    ‖monomial p (fun i => ι (u i)) J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p (fun i => ι (u i)) I * c I ^ p‖ := by
  choose x hx using hc
  have e : ∑ I, monomial p (fun i => ι (u i)) I * c I ^ p = ι (∑ I, monomial p u I * x I ^ p) := by
    rw [map_sum]; simp [map_mul, map_pow, map_monomial, hx]
  rw [e, hιn, ← map_monomial, hιn, ← hx J, hιn]
  exact hort x J

end PBasisIsometryMap

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LowerTriangularApproximation in
theorem hasPairApproximation_of_isPBasis (p : ℕ) [Fact p.Prime] (hGaussSectionExt : ExistsGaussSectionExtension.{u}) (hO : NormalizedPBasisOrthonormalInSectionClosure.{u} p) (hApproxPairInvariant : ApproxOfEmbeddingPairInvariant.{u} p)
    (N : Type u) [NormedField N] [IsUltrametricDist N] [CompleteSpace N] [CharP N p] (K₂ : Subfield N) (n : ℕ)
    (t : Fin n → K₂) (hcl : IsClosed (K₂ : Set N)) (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (hPB' : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => (t i : N)))
    (hort : ∀ (a : (Fin n → Fin p) → N) (J : Fin n → Fin p),
      ‖monomial p (fun i => (t i : N)) J‖ * ‖a J‖ ^ p ≤ ‖∑ I, monomial p (fun i => (t i : N)) I * a I ^ p‖) :
    HasPairApproximation K₂ := by
  intro a r r' hr hrr hpair
  obtain ⟨NT, _, _, _, ι, π, hιn, hπ, hG, hden⟩ := hGaussSectionExt N
  haveI : CharP NT p := charP_of_injective_ringHom ι.injective p
  have hιiso : Isometry ι := AddMonoidHomClass.isometry_of_norm ι hιn
  set K₂ι : Subfield NT := K₂.map ι with hK₂ι
  set L : Subfield NT := K₂ι ⊔ Subfield.closure (Set.range fun a => ((π a : NTˣ) : NT)) with hL
  set closureSubfield : Subfield NT := L.topologicalClosure with hClosureDef
  have hLKT : ∀ x ∈ L, x ∈ closureSubfield := fun x hx => subset_closure hx
  have hπKT : ∀ a, ((π a : NTˣ) : NT) ∈ closureSubfield := fun a =>
    hLKT _ ((le_sup_right : _ ≤ L) (Subfield.subset_closure ⟨a, rfl⟩))
  have hK₂ιKT : ∀ x ∈ K₂ι, x ∈ closureSubfield := fun x hx => hLKT _ ((le_sup_left : K₂ι ≤ L) hx)
  have hK₂KT : ∀ x ∈ K₂, ι x ∈ closureSubfield := fun x hx => hK₂ιKT _ (Subfield.mem_map.2 ⟨x, hx, rfl⟩)
  have hK₂N : K₂ι ≤ ι.fieldRange := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Subfield.mem_map.1 hx
    exact RingHom.mem_fieldRange.2 ⟨y, rfl⟩
  have hclN : IsClosed (ι.fieldRange : Set NT) := by
    rw [RingHom.coe_fieldRange]
    exact hιiso.isUniformInducing.isComplete_range.isClosed
  set t1 : Fin n → ι.fieldRange := fun i => ⟨ι (t i), RingHom.mem_fieldRange.2 ⟨_, rfl⟩⟩ with ht1
  have hPB1 : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t1 :=
    PBasisIsometryMap.isPBasis_map_of_bijective ι.rangeRestrictField ⟨fun x y h => ι.injective (congrArg Subtype.val h),
      fun y => by obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 y.2; exact ⟨x, Subtype.ext hx⟩⟩ hPB'
  have hne1 : ∀ i, ((t1 i : ι.fieldRange) : NT) ≠ 0 := fun i =>
    (map_ne_zero ι).2 (PBasisIsometryMap.ne_zero_of_isPBasis hPB' i)
  have hort1 : ∀ (c : (Fin n → Fin p) → ι.fieldRange) (J : Fin n → Fin p),
      ‖monomial p (fun i => ((t1 i : ι.fieldRange) : NT)) J‖ * ‖((c J : ι.fieldRange) : NT)‖ ^ p ≤
        ‖∑ I, monomial p (fun i => ((t1 i : ι.fieldRange) : NT)) I * ((c I : ι.fieldRange) : NT) ^ p‖ :=
    fun c J => PBasisIsometryMap.norm_monomial_mul_pow_le_norm_sum_map_of_isometry ι hιn (fun i => (t i : N)) hort (fun I => (c I : NT))
      (fun I => RingHom.mem_fieldRange.1 (c I).2) J
  have r1 := hO NT ι.fieldRange π n t1 hclN hPB1 hne1 hort1 hπ hG hden
  haveI : CompleteSpace closureSubfield := (Subfield.isClosed_topologicalClosure L).completeSpace_coe
  haveI : CharP closureSubfield p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff NT p x, ← map_natCast closureSubfield.subtype x]
    exact (map_eq_zero_iff closureSubfield.subtype Subtype.val_injective).symm⟩
  set K₂' : Subfield closureSubfield := K₂ι.comap closureSubfield.subtype with hK₂'
  have hclK : IsClosed (K₂ι : Set NT) := by
    rw [hK₂ι, Subfield.coe_map]
    exact (hιiso.isUniformInducing.isComplete_iff.2 hcl.isComplete).isClosed
  have hcl' : IsClosed (K₂' : Set closureSubfield) := hclK.preimage continuous_subtype_val
  let π' : Multiplicative ℝ →* closureSubfieldˣ :=
    { toFun := fun a => Units.mk0 (⟨((π a : NTˣ) : NT), hπKT a⟩ : closureSubfield)
        (fun h => (π a).ne_zero (congrArg Subtype.val h))
      map_one' := Units.ext (Subtype.ext (by simp))
      map_mul' := fun x y => Units.ext (Subtype.ext (by simp)) }
  have hπ'c : ∀ a, (((π' a : closureSubfieldˣ) : closureSubfield) : NT) = ((π a : NTˣ) : NT) := fun a => rfl
  set t' : Fin n → K₂' := fun i => ⟨⟨ι (t i), hK₂KT _ (t i).2⟩, Subfield.mem_map.2 ⟨t i, (t i).2, rfl⟩⟩ with ht'
  let f2 : K₂ →+* K₂' :=
    { toFun := fun x => ⟨⟨ι x, hK₂KT _ x.2⟩, Subfield.mem_map.2 ⟨x, x.2, rfl⟩⟩
      map_one' := Subtype.ext (Subtype.ext (map_one ι))
      map_mul' := fun x y => Subtype.ext (Subtype.ext (map_mul ι _ _))
      map_zero' := Subtype.ext (Subtype.ext (map_zero ι))
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add ι _ _)) }
  have hf2 : Function.Bijective f2 := by
    refine ⟨fun x y h => Subtype.ext (ι.injective (congrArg (fun z : K₂' => ((z : closureSubfield) : NT)) h)), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := Subfield.mem_map.1 (Subfield.mem_comap.1 y.2)
    exact ⟨⟨x, hx⟩, Subtype.ext (Subtype.ext hxy)⟩
  have hPB2 : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t' := PBasisIsometryMap.isPBasis_map_of_bijective f2 hf2 hPB
  have hne2 : ∀ i, ((t' i : K₂') : closureSubfield) ≠ 0 := fun i h =>
    hne1 i (congrArg Subtype.val h)
  have hort2 : ∀ (c : (Fin n → Fin p) → K₂') (J : Fin n → Fin p),
      ‖monomial p (fun i => ((t' i : K₂') : closureSubfield)) J‖ * ‖((c J : K₂') : closureSubfield)‖ ^ p ≤
        ‖∑ I, monomial p (fun i => ((t' i : K₂') : closureSubfield)) I * ((c I : K₂') : closureSubfield) ^ p‖ := by
    intro c J
    have e1 : ‖monomial p (fun i => ((t' i : K₂') : closureSubfield)) J‖ = ‖monomial p (fun i => ι (t i : N)) J‖ := by
      rw [show ‖monomial p (fun i => ((t' i : K₂') : closureSubfield)) J‖ = ‖closureSubfield.subtype (monomial p (fun i => ((t' i : K₂') : closureSubfield)) J)‖
        from rfl, PBasisIsometryMap.map_monomial]; rfl
    have e2 : ‖∑ I, monomial p (fun i => ((t' i : K₂') : closureSubfield)) I * ((c I : K₂') : closureSubfield) ^ p‖ =
        ‖∑ I, monomial p (fun i => ι (t i : N)) I * (((c I : K₂') : closureSubfield) : NT) ^ p‖ := by
      rw [show ‖∑ I, monomial p (fun i => ((t' i : K₂') : closureSubfield)) I * ((c I : K₂') : closureSubfield) ^ p‖ =
        ‖closureSubfield.subtype (∑ I, monomial p (fun i => ((t' i : K₂') : closureSubfield)) I * ((c I : K₂') : closureSubfield) ^ p)‖ from rfl,
        map_sum]
      simp only [map_mul, map_pow, PBasisIsometryMap.map_monomial]
      rfl
    rw [e1, e2, show ‖((c J : K₂') : closureSubfield)‖ = ‖(((c J : K₂') : closureSubfield) : NT)‖ from rfl]
    exact PBasisIsometryMap.norm_monomial_mul_pow_le_norm_sum_map_of_isometry ι hιn (fun i => (t i : N)) hort (fun I => (((c I : K₂') : closureSubfield) : NT))
      (fun I => by
        obtain ⟨x, _, hx⟩ := Subfield.mem_map.1 (Subfield.mem_comap.1 (c I).2)
        exact ⟨x, hx⟩) J
  have hπ' : ∀ a, ‖((π' a : closureSubfieldˣ) : closureSubfield)‖ = Real.exp (Multiplicative.toAdd a) := fun a => hπ a
  have hG' : IsGaussSection K₂' π' := by
    intro m b γ hγ
    have := hG m (fun i => ⟨(((b i : K₂') : closureSubfield) : NT), hK₂N (Subfield.mem_comap.1 (b i).2)⟩) γ hγ
    rw [show ‖∑ i, ((b i : K₂') : closureSubfield) * ((π' (Multiplicative.ofAdd (γ i)) : closureSubfieldˣ) : closureSubfield)‖ =
      ‖closureSubfield.subtype (∑ i, ((b i : K₂') : closureSubfield) * ((π' (Multiplicative.ofAdd (γ i)) : closureSubfieldˣ) : closureSubfield))‖ from rfl, map_sum]
    simp only [map_mul]
    exact this
  have hden' : ∀ y : closureSubfield, ∀ ε > 0, ∃ w ∈ K₂' ⊔ Subfield.closure (Set.range fun a => ((π' a : closureSubfieldˣ) : closureSubfield)),
      ‖y - w‖ < ε := by
    intro y ε hε
    have hy : (y : NT) ∈ closure (L : Set NT) := y.2
    obtain ⟨w₀, hw₀, hd⟩ := Metric.mem_closure_iff.1 hy ε hε
    have hmap : L ≤ (K₂' ⊔ Subfield.closure (Set.range fun a => ((π' a : closureSubfieldˣ) : closureSubfield))).map closureSubfield.subtype := by
      refine sup_le (fun x hx => ?_) ((Subfield.closure_le).2 ?_)
      · refine Subfield.mem_map.2 ⟨⟨x, hK₂ιKT x hx⟩, (le_sup_left : K₂' ≤ _) (Subfield.mem_comap.2 hx), rfl⟩
      · rintro _ ⟨a, rfl⟩
        exact Subfield.mem_map.2 ⟨(π' a : closureSubfield), (le_sup_right : _ ≤ K₂' ⊔ _) (Subfield.subset_closure ⟨a, rfl⟩), rfl⟩
    obtain ⟨w, hw, hwe⟩ := Subfield.mem_map.1 (hmap hw₀)
    refine ⟨w, hw, ?_⟩
    rw [← dist_eq_norm]
    show dist (y : NT) (w : NT) < ε
    rw [show ((w : closureSubfield) : NT) = w₀ from hwe]
    exact hd
  have r2 := hO closureSubfield K₂' π' n t' hcl' hPB2 hne2 hort2 hπ' hG' hden'
  set z : Fin n → closureSubfield := fun a => ((t' a : K₂') : closureSubfield) /
    ((π' (Multiplicative.ofAdd (Real.log ‖((t' a : K₂') : closureSubfield)‖)) : closureSubfieldˣ) : closureSubfield) with hz
  have hzN : (fun s => ((z s : closureSubfield) : NT)) = fun a => ((t1 a : ι.fieldRange) : NT) /
      ((π (Multiplicative.ofAdd (Real.log ‖((t1 a : ι.fieldRange) : NT)‖)) : NTˣ) : NT) := by
    funext s; rfl
  have hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => ((z s : closureSubfield) : NT)) := by rw [hzN]; exact r1
  obtain ⟨r'', hr1, hr2⟩ := exists_between hrr
  have hpairT : ForallIsometricEmbeddingPairs closureSubfield (fun _ _ ι₁ ι₂ => ‖ι₁ (ι a) - ι₂ (ι a)‖ ≤ r) := by
    intro Ω _ _ ι₁ ι₂ hι hK
    exact hpair Ω (ι₁.comp ι) (ι₂.comp ι) (fun x => ⟨by rw [RingHom.comp_apply, (hι _).1, hιn],
      by rw [RingHom.comp_apply, (hι _).2, hιn]⟩) (fun x hx => hK _ (hK₂KT x hx))
  obtain ⟨c, hcKT, hc⟩ := hApproxPairInvariant NT closureSubfield n z r2 hz1 (ι a) r r'' hr hr1 hpairT
  obtain ⟨c', hc', hlt⟩ := GaussSectionEvaluation.distToSubfieldLeSectionClosureCompositum NT ι.fieldRange K₂ι π hK₂N hπ hG (ι a)
    (RingHom.mem_fieldRange.2 ⟨a, rfl⟩) c hcKT (r' - r'') (by linarith)
  obtain ⟨k, hk, rfl⟩ := Subfield.mem_map.1 hc'
  refine ⟨k, hk, ?_⟩
  rw [← map_sub, hιn] at hlt
  linarith
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
end

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

section
variable (p : ℕ) [Fact p.Prime]

theorem memOfInvariantUnderEmbeddingPairs (hO : NormalizedPBasisOrthonormalInSectionClosure.{u} p) : MemOfInvariantUnderEmbeddingPairs.{u} p := by
  intro N _ _ _ _ K₂ n t hcl hPB hPB' hort a h
  exact LowerTriangularApproximation.mem_of_hasPairApproximation_of_isClosed K₂
    (hasPairApproximation_of_isPBasis p GaussNormGroupAlgebra.existsGaussSectionExtension hO (Desingularization.LogResolution.AdditivePolynomials.approxOfEmbeddingPairInvariant_of_amalgamationProperty existsIsometricCompleteAlgClosed amalgamationProperty) N K₂ n t hcl hPB hPB' hort) hcl a h

theorem unitriangularApproxOfPairWeightedBounds (hO : NormalizedPBasisOrthonormalInSectionClosure.{u} p) : UnitriangularApproxOfPairWeightedBounds.{u} p := by
  intro N _ _ _ _ K₂ n m t c mm hcl hPB hPB' hort hcp hd hup hW ρ₁ hρ
  exact LowerTriangularApproximation.exists_unitriangular_approx_of_hasPairApproximation K₂
    (hasPairApproximation_of_isPBasis p GaussNormGroupAlgebra.existsGaussSectionExtension hO (Desingularization.LogResolution.AdditivePolynomials.approxOfEmbeddingPairInvariant_of_amalgamationProperty existsIsometricCompleteAlgClosed amalgamationProperty) N K₂ n t hcl hPB hPB' hort)
    c mm hcp hd hup (fun Ω _ _ ι₁ ι₂ hι hK => (hW Ω ι₁ ι₂ hι hK).2.1) ρ₁ hρ

end
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
