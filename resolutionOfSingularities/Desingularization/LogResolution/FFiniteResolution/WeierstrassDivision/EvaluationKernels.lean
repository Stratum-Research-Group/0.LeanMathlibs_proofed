import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesProperties
universe u

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

open Filter Topology

namespace SubstSeries.IsolatedZeros

variable {Ω : Type u} [NontriviallyNormedField Ω] {F₁ : Subfield Ω}

lemma eval_smul {a : ℕ} (c : Ω) (g : MvPowerSeries (Fin a) Ω) (z : Fin a → Ω) :
    eval (c • g) z = c * eval g z := by
  unfold eval
  rw [← tsum_mul_left]
  congr 1; ext m
  rw [MvPowerSeries.coeff_smul, mul_assoc]

lemma eval_zero {a : ℕ} (z : Fin a → Ω) : eval (0 : MvPowerSeries (Fin a) Ω) z = 0 := by
  simp [eval]

lemma memSubstSeries_of_memIntegralSubstSeries {a : ℕ} {g : MvPowerSeries (Fin a) Ω} (hg : MemIntegralSubstSeries F₁ g) : MemSubstSeries F₁ g :=
  ⟨1, g, hg, (one_smul _ _).symm⟩

lemma memSubstSeries_C (hS : SubstSeriesIsSubring F₁) {a : ℕ} (c : Ω) :
    MemSubstSeries F₁ (MvPowerSeries.C c : MvPowerSeries (Fin a) Ω) :=
  ⟨c, 1, (hS a).1.1, by rw [MvPowerSeries.smul_eq_C_mul, mul_one]⟩

lemma memSubstSeries_X (hC : ContainsConstantsAndVariables F₁) {a : ℕ} (i : Fin a) :
    MemSubstSeries F₁ (MvPowerSeries.X i : MvPowerSeries (Fin a) Ω) :=
  memSubstSeries_of_memIntegralSubstSeries ((hC a).2.2 i)

lemma mem_idealZeroLocus (hS : SubstSeriesIsSubring F₁) {a : ℕ} (I : Ideal (substSeries F₁ hS a)) (z : Fin a → Ω) :
    z ∈ idealZeroLocus hS I ↔ z ∈ OpenUnitPolydisc a ∧ ∀ f : substSeries F₁ hS a, f ∈ I → eval (f : MvPowerSeries (Fin a) Ω) z = 0 := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun f hf => h2 _ ⟨f, hf, rfl⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rintro _ ⟨f, hf, rfl⟩; exact h2 f hf⟩

noncomputable def evalRingHom (hS : SubstSeriesIsSubring F₁) (hEv : EvalSummableRingHom F₁) {a : ℕ} {z : Fin a → Ω} (hz : z ∈ OpenUnitPolydisc a) :
    substSeries F₁ hS a →+* Ω where
  toFun f := eval (f : MvPowerSeries (Fin a) Ω) z
  map_one' := (hEv a z hz).2.1
  map_mul' f g := ((hEv a z hz).2.2.1 f g f.2 g.2).2
  map_zero' := eval_zero z
  map_add' f g := ((hEv a z hz).2.2.1 f g f.2 g.2).1

lemma evalRingHom_apply (hS : SubstSeriesIsSubring F₁) (hEv : EvalSummableRingHom F₁) {a : ℕ} {z : Fin a → Ω} (hz : z ∈ OpenUnitPolydisc a)
    (f : substSeries F₁ hS a) : evalRingHom hS hEv hz f = eval (f : MvPowerSeries (Fin a) Ω) z := rfl

noncomputable def XSubC (hS : SubstSeriesIsSubring F₁) (hC : ContainsConstantsAndVariables F₁) {a : ℕ} (i : Fin a) (c : Ω) : substSeries F₁ hS a :=
  ⟨MvPowerSeries.X i, memSubstSeries_X hC i⟩ - ⟨MvPowerSeries.C c, memSubstSeries_C hS c⟩

lemma evalRingHom_XSubC (hS : SubstSeriesIsSubring F₁) (hC : ContainsConstantsAndVariables F₁) (hEv : EvalSummableRingHom F₁) {a : ℕ} (i : Fin a) (c : Ω)
    {v : Fin a → Ω} (hv : v ∈ OpenUnitPolydisc a) : evalRingHom hS hEv hv (XSubC hS hC i c) = v i - c := by
  rw [XSubC, map_sub, evalRingHom_apply, evalRingHom_apply]
  rw [(hEv a v hv).2.2.2.2 i, (hEv a v hv).2.2.2.1]

lemma eq_of_forall_mem_evalKernel_eval_eq_zero (hS : SubstSeriesIsSubring F₁) (hC : ContainsConstantsAndVariables F₁) (hEv : EvalSummableRingHom F₁) {a : ℕ} {z w : Fin a → Ω}
    (hz : z ∈ OpenUnitPolydisc a) (hw : w ∈ OpenUnitPolydisc a) (m : Ideal (substSeries F₁ hS a))
    (hm : ∀ f : substSeries F₁ hS a, f ∈ m ↔ eval (f : MvPowerSeries (Fin a) Ω) z = 0)
    (hwm : ∀ f : substSeries F₁ hS a, f ∈ m → eval (f : MvPowerSeries (Fin a) Ω) w = 0) : w = z := by
  funext i
  have h1 : XSubC hS hC i (z i) ∈ m := by
    rw [hm, ← evalRingHom_apply hS hEv hz, evalRingHom_XSubC hS hC hEv i (z i) hz, sub_self]
  have h2 := hwm _ h1
  rw [← evalRingHom_apply hS hEv hw, evalRingHom_XSubC hS hC hEv i (z i) hw] at h2
  exact sub_eq_zero.mp h2

lemma exists_pos_norm_eval_sub_eval_lt (hLip : EvalLipschitzBoundNonneg F₁) {a : ℕ} {f : MvPowerSeries (Fin a) Ω} (hf : MemSubstSeries F₁ f)
    {z : Fin a → Ω} (hz : z ∈ OpenUnitPolydisc a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w ∈ OpenUnitPolydisc a, (∀ i, ‖w i - z i‖ < δ) → ‖eval f w - eval f z‖ < ε := by
  obtain ⟨c, g, hg, rfl⟩ := hf
  refine ⟨ε / (‖c‖ + 1), by positivity, fun w hw hwz => ?_⟩
  rw [eval_smul, eval_smul, ← mul_sub, norm_mul]
  have h := (hLip a g hg z hz).2 w hw (ε / (‖c‖ + 1)) (by positivity) (fun i => (hwz i).le)
  calc ‖c‖ * ‖eval g w - eval g z‖ ≤ ‖c‖ * (ε / (‖c‖ + 1)) := by gcongr
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg c]

lemma exists_pos_forall_mem_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (Q : ι → ℝ → Prop)
    (hQ : ∀ i δ δ', 0 < δ' → δ' ≤ δ → Q i δ → Q i δ') (h : ∀ i ∈ s, ∃ δ > 0, Q i δ) :
    ∃ δ > 0, ∀ i ∈ s, Q i δ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert j s hj ih =>
    obtain ⟨δ₁, h₁, hq₁⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨δ₂, h₂, hq₂⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hQ _ _ _ (lt_min h₁ h₂) (min_le_right _ _) hq₂
    · exact hQ _ _ _ (lt_min h₁ h₂) (min_le_left _ _) (hq₁ i hi)

lemma isIsolatedZero_of_mem_minimalPrimes (hS : SubstSeriesIsSubring F₁) (hC : ContainsConstantsAndVariables F₁) (hEv : EvalSummableRingHom F₁) (hLip : EvalLipschitzBoundNonneg F₁)
    (hN : SubstSeriesNoetherian hS) (hMax : MaximalIdealsEvalKernels hS) {a : ℕ} (I : Ideal (substSeries F₁ hS a)) {z : Fin a → Ω}
    (hz : z ∈ OpenUnitPolydisc a) (M : Ideal (substSeries F₁ hS a))
    (hM : ∀ f : substSeries F₁ hS a, f ∈ M ↔ eval (f : MvPowerSeries (Fin a) Ω) z = 0) (hmin : M ∈ I.minimalPrimes) :
    IsIsolatedZero (Subtype.val '' (I : Set (substSeries F₁ hS a))) z := by
  classical
  haveI := hN a
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  have hzI : z ∈ idealZeroLocus hS I := by
    rw [mem_idealZeroLocus]; exact ⟨hz, fun f hf => (hM f).1 (hmin.1.2 hf)⟩
  let T := hfin.toFinset.filter (· ≠ M)
  obtain ⟨δ, hδ, hT⟩ := exists_pos_forall_mem_finset T
    (fun p δ => ∃ f : substSeries F₁ hS a, f ∈ p ∧ ∀ w ∈ OpenUnitPolydisc a, (∀ i, ‖w i - z i‖ < δ) →
      eval (f : MvPowerSeries (Fin a) Ω) w ≠ 0)
    (fun p δ δ' _ hle ⟨f, hf, h⟩ => ⟨f, hf, fun w hw hd => h w hw (fun i => (hd i).trans_le hle)⟩)
    (by
      intro p hp
      simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset] at hp
      have : ∃ f : substSeries F₁ hS a, f ∈ p ∧ eval (f : MvPowerSeries (Fin a) Ω) z ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have hpM : p ≤ M := fun f hf => (hM f).2 (hcon f hf)
        exact hp.2 (le_antisymm hpM (hmin.2 hp.1.1 hpM))
      obtain ⟨f, hf, hfz⟩ := this
      obtain ⟨δ, hδ, hc⟩ := exists_pos_norm_eval_sub_eval_lt hLip f.2 hz (norm_pos_iff.mpr hfz)
      refine ⟨δ, hδ, f, hf, fun w hw hd h0 => ?_⟩
      have := hc w hw hd
      rw [h0, zero_sub, norm_neg] at this
      exact lt_irrefl _ this)
  refine ⟨hzI, δ, hδ, fun w hw hd => ?_⟩
  have hw' : w ∈ idealZeroLocus hS I := hw
  rw [mem_idealZeroLocus] at hw'
  obtain ⟨m, hmax, hm⟩ := (hMax a).2 w hw'.1
  have hIm : I ≤ m := fun f hf => (hm f).2 (hw'.2 f hf)
  obtain ⟨p, hp, hpm⟩ := Ideal.exists_minimalPrimes_le hIm
  by_cases hpM : p = M
  · subst hpM
    exact eq_of_forall_mem_evalKernel_eval_eq_zero hS hC hEv hz hw'.1 p hM (fun f hf => (hm f).1 (hpm hf))
  · have hpT : p ∈ T := by simp [T, hp, hpM]
    obtain ⟨f, hf, hne⟩ := hT p hpT
    exact absurd ((hm f).1 (hpm hf)) (hne w hw'.1 hd)

lemma isolatedZerosFinite_of_posHasDimNoIsolatedZero (hS : SubstSeriesIsSubring F₁) (hC : ContainsConstantsAndVariables F₁) (hEv : EvalSummableRingHom F₁) (hN : SubstSeriesNoetherian hS)
    (hFO : PrimeHasDimensionExists hS) (hD0 : HasDimensionZeroIsMaximal hS) (hMax : MaximalIdealsEvalKernels hS) (hP : PosHasDimNoIsolatedZero hS) :
    IsolatedZerosFinite hS := by
  intro a I
  haveI := hN a
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  refine (hfin.biUnion (t := fun p => {w | w ∈ idealZeroLocus hS p ∧ p.IsMaximal}) ?_).subset ?_
  · intro p _
    apply Set.Subsingleton.finite
    rintro w ⟨hw, hmx⟩ w' ⟨hw', -⟩
    obtain ⟨c, hc, hm⟩ := (hMax a).1 p hmx
    rw [mem_idealZeroLocus] at hw hw'
    exact (eq_of_forall_mem_evalKernel_eval_eq_zero hS hC hEv hc hw.1 p hm hw.2).trans (eq_of_forall_mem_evalKernel_eval_eq_zero hS hC hEv hc hw'.1 p hm hw'.2).symm
  · intro z hz
    have hz0 : z ∈ idealZeroLocus hS I := hz.1
    rw [mem_idealZeroLocus] at hz0
    obtain ⟨m, hmax, hm⟩ := (hMax a).2 z hz0.1
    have hIm : I ≤ m := fun f hf => (hm f).2 (hz0.2 f hf)
    obtain ⟨p, hp, hpm⟩ := Ideal.exists_minimalPrimes_le hIm
    have hzp : z ∈ idealZeroLocus hS p := by
      rw [mem_idealZeroLocus]; exact ⟨hz0.1, fun f hf => (hm f).1 (hpm hf)⟩
    have hisop : IsIsolatedZero (Subtype.val '' (p : Set (substSeries F₁ hS a))) z := by
      obtain ⟨-, δ, hδ, h⟩ := hz
      refine ⟨hzp, δ, hδ, fun z' hz' hd => h z' ?_ hd⟩
      have hz'' : z' ∈ idealZeroLocus hS p := hz'
      show z' ∈ idealZeroLocus hS I
      rw [mem_idealZeroLocus] at hz'' ⊢
      exact ⟨hz''.1, fun f hf => hz''.2 f (hp.1.2 hf)⟩
    simp only [Set.mem_iUnion]
    refine ⟨p, hp, hzp, ?_⟩
    haveI := hp.1.1
    obtain ⟨e, he⟩ := hFO a p hp.1.1
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · exact hD0 a p hp.1.1 he
    · exact absurd hisop (hP a p e hp.1.1 he hpos z)

section

lemma embedFirstVars_eq_rename {d a : ℕ} (h : d ≤ a) (g : MvPowerSeries (Fin d) Ω) :
    embedFirstVars h g = MvPowerSeries.rename (Fin.castLEEmb h) g := by
  rw [MvPowerSeries.rename_eq_subst]
  simp only [embedFirstVars, MvPowerSeries.substAlgHom_apply]
  rfl

lemma sumFinsuppEquivProdFinsupp_symm_embDomain {k d a : ℕ} (e : Fin d ↪ Fin a) (n : Fin k →₀ ℕ) (m : Fin d →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (n, Finsupp.embDomain e m) =
      Finsupp.embDomain ((Function.Embedding.refl (Fin k)).sumMap e)
        (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) := by
  ext x
  rcases x with i | j
  · have : (Sum.inl i : Fin k ⊕ Fin a) = ((Function.Embedding.refl (Fin k)).sumMap e) (Sum.inl i) := rfl
    rw [this, Finsupp.embDomain_apply_self]
    simp
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨j', rfl⟩ := hj
      have : (Sum.inr (e j') : Fin k ⊕ Fin a) = ((Function.Embedding.refl (Fin k)).sumMap e) (Sum.inr j') := rfl
      rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr, this]
      simp only [Finsupp.embDomain_apply_self, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
    · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr, Finsupp.embDomain_of_notMem_range _ _ _ hj,
        Finsupp.embDomain_of_notMem_range]
      rintro ⟨t, ht⟩
      rcases t with t | t
      · simp at ht
      · exact hj ⟨t, by simpa using ht⟩

lemma mem_range_mapDomain_of_mapDomain_sumMap_eq {k d a : ℕ} (e : Fin d ↪ Fin a) (n : Fin k →₀ ℕ) (x : Fin a →₀ ℕ)
    (w : Fin k ⊕ Fin d →₀ ℕ)
    (hw : Finsupp.mapDomain ((Function.Embedding.refl (Fin k)).sumMap e) w =
      Finsupp.sumFinsuppEquivProdFinsupp.symm (n, x)) : x ∈ Set.range (Finsupp.mapDomain e) := by
  refine ⟨Finsupp.equivFunOnFinite.symm (fun j => w (Sum.inr j)), ?_⟩
  ext j
  have hx : x j = Finsupp.sumFinsuppEquivProdFinsupp.symm (n, x) (Sum.inr j) := by
    rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
  rw [hx, ← hw]
  by_cases hj : j ∈ Set.range e
  · obtain ⟨j', rfl⟩ := hj
    have : (Sum.inr (e j') : Fin k ⊕ Fin a) = ((Function.Embedding.refl (Fin k)).sumMap e) (Sum.inr j') := rfl
    rw [Finsupp.mapDomain_apply_of_injective e.injective, this, Finsupp.mapDomain_apply_of_injective
      ((Function.Embedding.refl (Fin k)).sumMap e).injective]
    simp
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hj, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨t, ht⟩
    rcases t with t | t
    · simp at ht
    · exact hj ⟨t, by simpa using ht⟩

lemma rename_substPoint {k d a : ℕ} (e : Fin d ↪ Fin a) (y : Fin k → Ω)
    (G : MvPowerSeries (Fin k ⊕ Fin d) F₁) :
    MvPowerSeries.rename e (substPoint F₁ y G) =
      substPoint F₁ y (MvPowerSeries.rename ((Function.Embedding.refl (Fin k)).sumMap e) G) := by
  ext x
  by_cases hx : x ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨m, rfl⟩ := hx
    rw [← Finsupp.embDomain_eq_mapDomain, MvPowerSeries.coeff_embDomain_rename]
    change (∑' n : Fin k →₀ ℕ, _) = ∑' n : Fin k →₀ ℕ, _
    congr 1; ext n
    rw [sumFinsuppEquivProdFinsupp_symm_embDomain, MvPowerSeries.coeff_embDomain_rename]
  · rw [MvPowerSeries.coeff_rename_eq_zero _ _ hx]
    have h0 : ∀ n : Fin k →₀ ℕ, MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, x))
        (MvPowerSeries.rename ((Function.Embedding.refl (Fin k)).sumMap e) G) = 0 := by
      intro n
      apply MvPowerSeries.coeff_rename_eq_zero
      rintro ⟨w, hw⟩
      exact hx (mem_range_mapDomain_of_mapDomain_sumMap_eq e n x w hw)
    have h1 : ∀ n : Fin k →₀ ℕ, ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, x))
        (MvPowerSeries.rename ((Function.Embedding.refl (Fin k)).sumMap e) G) : F₁) : Ω) *
          ∏ i, y i ^ n i = 0 := fun n => by rw [h0 n]; simp
    change (0 : Ω) = ∑' n : Fin k →₀ ℕ, _
    simp only [h1, tsum_zero]

lemma memSubstSeries_embedFirstVars {d a : ℕ} (h : d ≤ a) {g : MvPowerSeries (Fin d) Ω} (hg : MemSubstSeries F₁ g) :
    MemSubstSeries F₁ (embedFirstVars h g) := by
  obtain ⟨c, g', ⟨k, y, G, hy, rfl⟩, rfl⟩ := hg
  refine ⟨c, substPoint F₁ y (MvPowerSeries.rename ((Function.Embedding.refl (Fin k)).sumMap (Fin.castLEEmb h)) G),
    ⟨k, y, _, hy, rfl⟩, ?_⟩
  rw [map_smul, embedFirstVars_eq_rename, rename_substPoint]

end

section

noncomputable def linearChangeInclAlgHom {d a : ℕ} (h : d ≤ a) (A : Matrix (Fin a) (Fin a) F₁) :
    MvPowerSeries (Fin d) Ω →ₐ[Ω] MvPowerSeries (Fin a) Ω :=
  (linearSubst (A.map (↑))).comp (embedFirstVars h)

lemma linearChangeInclAlgHom_C {d a : ℕ} (h : d ≤ a) (A : Matrix (Fin a) (Fin a) F₁) (c : Ω) :
    linearChangeInclAlgHom h A (MvPowerSeries.C c) = MvPowerSeries.C c := by
  have := (linearChangeInclAlgHom h A).commutes c
  simpa [MvPowerSeries.algebraMap_apply] using this

lemma memSubstSeries_linearChangeInclAlgHom (hLin : LinearSubstPreserves F₁) {d a : ℕ} (h : d ≤ a) (A : Matrix (Fin a) (Fin a) F₁)
    (hA : IsUnit A) {g : MvPowerSeries (Fin d) Ω} (hg : MemSubstSeries F₁ g) : MemSubstSeries F₁ (linearChangeInclAlgHom h A g) :=
  (hLin a A hA _).1 (memSubstSeries_embedFirstVars h hg)

noncomputable def linearChangeInclRingHom (hS : SubstSeriesIsSubring F₁) (hLin : LinearSubstPreserves F₁) {d a : ℕ} (h : d ≤ a)
    (A : Matrix (Fin a) (Fin a) F₁) (hA : IsUnit A) : substSeries F₁ hS d →+* substSeries F₁ hS a where
  toFun g := ⟨linearChangeInclAlgHom h A g, memSubstSeries_linearChangeInclAlgHom hLin h A hA g.2⟩
  map_one' := Subtype.ext (map_one (linearChangeInclAlgHom h A))
  map_mul' f g := Subtype.ext (map_mul (linearChangeInclAlgHom h A) (f : MvPowerSeries (Fin d) Ω) g)
  map_zero' := Subtype.ext (map_zero (linearChangeInclAlgHom h A))
  map_add' f g := Subtype.ext (map_add (linearChangeInclAlgHom h A) (f : MvPowerSeries (Fin d) Ω) g)

lemma coe_linearChangeInclRingHom (hS : SubstSeriesIsSubring F₁) (hLin : LinearSubstPreserves F₁) {d a : ℕ} (h : d ≤ a)
    (A : Matrix (Fin a) (Fin a) F₁) (hA : IsUnit A) (g : substSeries F₁ hS d) :
    ((linearChangeInclRingHom hS hLin h A hA g : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) = linearChangeInclAlgHom h A g := rfl

lemma finite_of_forall_sub_sum_mem {R A : Type*} [CommRing R] [CommRing A] (φ₀ : R →+* A) (q : Ideal A) (s : Finset A)
    (hs : ∀ f, ∃ c : A → R, f - ∑ x ∈ s, φ₀ (c x) * x ∈ q) :
    letI := ((Ideal.Quotient.mk q).comp φ₀).toAlgebra
    Module.Finite R (A ⧸ q) := by
  classical
  letI := ((Ideal.Quotient.mk q).comp φ₀).toAlgebra
  refine ⟨⟨s.image (Ideal.Quotient.mk q), ?_⟩⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc⟩ := hs f
  have : Ideal.Quotient.mk q f = ∑ x ∈ s, c x • Ideal.Quotient.mk q x := by
    rw [Ideal.Quotient.eq.mpr hc, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, RingHom.comp_apply]
  rw [this]
  exact Submodule.sum_mem _ fun x hx =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)))

end

lemma update_add_mem_openUnitPolydisc [IsUltrametricDist Ω] {d : ℕ} {τ : Fin d → Ω} (hτ : τ ∈ OpenUnitPolydisc d) (i : Fin d) {ε : Ω}
    (hε : ‖ε‖ < 1) : Function.update τ i (τ i + ε) ∈ OpenUnitPolydisc d := by
  intro j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hτ j) hε)
  · rw [Function.update_of_ne hj]; exact hτ j

lemma hasDimTwoCutNoIsolatedZero_of_integrallyClosed [IsUltrametricDist Ω] (hS : SubstSeriesIsSubring F₁) (hC : ContainsConstantsAndVariables F₁) (hEv : EvalSummableRingHom F₁)
    (hLip : EvalLipschitzBoundNonneg F₁) (hLin : LinearSubstPreserves F₁) (hN : SubstSeriesNoetherian hS) (hFO : PrimeHasDimensionExists hS)
    (hD0 : HasDimensionZeroIsMaximal hS) (hMax : MaximalIdealsEvalKernels hS) (hNorm : SubstSeriesIntegrallyClosed hS) (hP : PosHasDimNoIsolatedZero hS) :
    HasDimTwoCutNoIsolatedZero hS := by
  intro a q d hq hdim hd h z hz hhz hiso
  rw [mem_idealZeroLocus] at hz
  obtain ⟨M, hMmax, hM⟩ := (hMax a).2 z hz.1
  have hqM : q ≤ M := fun f hf => (hM f).2 (hz.2 f hf)
  have hhM : h ∈ M := (hM h).2 hhz
  have hJM : q ⊔ Ideal.span {h} ≤ M := sup_le hqM ((Ideal.span_singleton_le_iff_mem _).2 hhM)
  obtain ⟨p, hp, hpM⟩ := Ideal.exists_minimalPrimes_le hJM
  have hpprime := hp.1.1
  have hqp : q ≤ p := le_sup_left.trans hp.1.2
  have hzp : z ∈ idealZeroLocus hS p := by
    rw [mem_idealZeroLocus]; exact ⟨hz.1, fun f hf => (hM f).1 (hpM hf)⟩
  have hisop : IsIsolatedZero (Subtype.val '' (p : Set (substSeries F₁ hS a))) z := by
    obtain ⟨-, δ, hδ, hi⟩ := hiso
    refine ⟨hzp, δ, hδ, fun z' hz' hdz => hi z' ⟨hz'.1, ?_⟩ hdz⟩
    rintro _ (⟨f, hf, rfl⟩ | hx)
    · exact hz'.2 _ ⟨f, hp.1.2 (Ideal.mem_sup_left hf), rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hz'.2 _ ⟨h, hp.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self h)), rfl⟩
  by_cases hpmax : p.IsMaximal
  swap
  · obtain ⟨e, he⟩ := hFO a p hpprime
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · exact hpmax (hD0 a p hpprime he)
    · exact hP a p e hpprime he hpos z hisop
  have hpEq : p = M := hpmax.eq_of_le hMmax.ne_top hpM
  have := hN a
  have hK : (p.map (Ideal.Quotient.mk q)).height ≤ 1 := Ideal.map_height_le_one_of_mem_minimalPrimes hp
  obtain ⟨hdle, A, hA, hinj, s, hspan⟩ := hdim
  set φ₀ := linearChangeInclRingHom hS hLin hdle A hA with hφ₀
  letI : Algebra (substSeries F₁ hS d) (substSeries F₁ hS a ⧸ q) := ((Ideal.Quotient.mk q).comp φ₀).toAlgebra
  have hinj' : Function.Injective (algebraMap (substSeries F₁ hS d) (substSeries F₁ hS a ⧸ q)) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hg
    exact Subtype.ext (hinj g g.2 (φ₀ g) rfl hg)
  haveI : FaithfulSMul (substSeries F₁ hS d) (substSeries F₁ hS a ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj'
  haveI : Module.Finite (substSeries F₁ hS d) (substSeries F₁ hS a ⧸ q) := finite_of_forall_sub_sum_mem φ₀ q s (fun f => by
    obtain ⟨c, y, hc, hy, hmem⟩ := hspan f
    refine ⟨fun x => ⟨c x, hc x⟩, ?_⟩
    have e : ∑ x ∈ s, φ₀ ⟨c x, hc x⟩ * x = ∑ x ∈ s, y x * x := Finset.sum_congr rfl fun x _ => by
      rw [show φ₀ ⟨c x, hc x⟩ = y x from Subtype.ext (hy x).symm]
    show f - ∑ x ∈ s, φ₀ ⟨c x, hc x⟩ * x ∈ q
    rw [e]; exact hmem)
  haveI : IsIntegrallyClosed (substSeries F₁ hS d) := hNorm d
  haveI : Algebra.HasGoingDown (substSeries F₁ hS d) (substSeries F₁ hS a ⧸ q) := inferInstance
  have hPprime : (p.map (Ideal.Quotient.mk q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hm' : ∀ g : substSeries F₁ hS d, g ∈ (p.map (Ideal.Quotient.mk q)).under (substSeries F₁ hS d) ↔
      eval (linearChangeInclAlgHom hdle A (g : MvPowerSeries (Fin d) Ω)) z = 0 := by
    intro g
    change Ideal.Quotient.mk q (φ₀ g) ∈ p.map (Ideal.Quotient.mk q) ↔ _
    rw [Ideal.mem_quotient_iff_mem hqp, hpEq, hM]
    rfl
  have hm'max : ((p.map (Ideal.Quotient.mk q)).under (substSeries F₁ hS d)).IsMaximal := by
    have e : (p.map (Ideal.Quotient.mk q)).under (substSeries F₁ hS d) = RingHom.ker ((evalRingHom hS hEv hz.1).comp φ₀) := by
      ext g; rw [hm', RingHom.mem_ker]; rfl
    rw [e]
    refine RingHom.ker_isMaximal_of_surjective _ fun c => ⟨⟨MvPowerSeries.C c, memSubstSeries_C hS c⟩, ?_⟩
    show eval (linearChangeInclAlgHom hdle A (MvPowerSeries.C c)) z = c
    rw [linearChangeInclAlgHom_C, (hEv a z hz.1).2.2.2.1]
  obtain ⟨τ, hτ, hτm⟩ := (hMax d).1 _ hm'max
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  let u := XSubC hS hC i0 (τ i0)
  have hu_ev : ∀ {w : Fin d → Ω} (hw : w ∈ OpenUnitPolydisc d), evalRingHom hS hEv hw u = w i0 - τ i0 :=
    fun hw => evalRingHom_XSubC hS hC hEv i0 (τ i0) hw
  have hu : u ∈ (p.map (Ideal.Quotient.mk q)).under (substSeries F₁ hS d) :=
    (hτm u).2 (by rw [← evalRingHom_apply hS hEv hτ, hu_ev hτ, sub_self])
  obtain ⟨P1, hP1, hP1m⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).2 hu)
  haveI := hP1.1.1
  have hP1bot : ⊥ < P1 := by
    refine bot_lt_iff_ne_bot.2 fun hb => ?_
    have hu0 : u = 0 := by
      have : u ∈ P1 := hP1.1.2 (Ideal.mem_span_singleton_self u)
      rwa [hb, Ideal.mem_bot] at this
    obtain ⟨ε, hε0, hε1⟩ := NormedField.exists_norm_lt Ω one_pos
    have hw := update_add_mem_openUnitPolydisc hτ i0 hε1
    have := hu_ev hw
    rw [hu0, map_zero, Function.update_self, add_sub_cancel_left] at this
    exact (norm_pos_iff.1 hε0) this.symm
  have hP1lt : P1 < (p.map (Ideal.Quotient.mk q)).under (substSeries F₁ hS d) := by
    refine lt_of_le_of_ne hP1m fun heq => ?_
    have hiso' := isIsolatedZero_of_mem_minimalPrimes hS hC hEv hLip hN hMax (Ideal.span {u}) hτ _ hτm (by rw [← heq]; exact hP1)
    obtain ⟨-, δ, hδ, hi⟩ := hiso'
    obtain ⟨ε, hε0, hε1⟩ := NormedField.exists_norm_lt Ω (lt_min hδ one_pos)
    have hw := update_add_mem_openUnitPolydisc hτ i1 (hε1.trans_le (min_le_right _ _))
    have hwz : Function.update τ i1 (τ i1 + ε) ∈ idealZeroLocus hS (Ideal.span {u}) := by
      rw [mem_idealZeroLocus]
      refine ⟨hw, fun f hf => ?_⟩
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hf
      rw [← evalRingHom_apply hS hEv hw, map_mul, hu_ev hw, Function.update_of_ne h01.symm, sub_self, mul_zero]
    have := hi _ hwz (fun i => by
      by_cases hi1 : i = i1
      · subst hi1; rw [Function.update_self, add_sub_cancel_left]; exact hε1.trans_le (min_le_left _ _)
      · rw [Function.update_of_ne hi1, sub_self, norm_zero]; exact hδ)
    have h2 := congrFun this i1
    rw [Function.update_self, add_eq_left] at h2
    exact (norm_pos_iff.1 hε0) h2
  haveI : (p.map (Ideal.Quotient.mk q)).IsPrime := hPprime
  haveI : ((p.map (Ideal.Quotient.mk q)).under (substSeries F₁ hS d)).IsPrime := hm'max.isPrime
  obtain ⟨P', hP'lt, hP'prime, hP'over⟩ :=
    Ideal.exists_ideal_lt_liesOver_of_lt (p.map (Ideal.Quotient.mk q)) hP1lt
  haveI := hP'prime
  haveI := hP'over
  haveI : (⊥ : Ideal (substSeries F₁ hS d)).IsPrime := Ideal.isPrime_bot
  obtain ⟨P'', hP''lt, hP''prime, -⟩ := Ideal.exists_ideal_lt_liesOver_of_lt P' hP1bot
  haveI := hP''prime
  haveI : (p.map (Ideal.Quotient.mk q)).FiniteHeight :=
    ⟨Or.inr (lt_of_le_of_lt hK (WithTop.coe_lt_top 1)).ne⟩
  haveI : P'.FiniteHeight := Ideal.finiteHeight_of_le hP'lt.le hPprime.ne_top
  have e1 := Ideal.height_strict_mono_of_isPrime_of_isPrime hP'lt
  have e2 := Ideal.height_strict_mono_of_isPrime_of_isPrime hP''lt
  have e3 : P'.height = 0 := ENat.lt_one_iff_eq_zero.1 (lt_of_lt_of_le e1 hK)
  rw [e3] at e2
  exact absurd e2 not_lt_zero'

section

open Polynomial

lemma exists_mem_roots_norm_sub_pow_le [IsAlgClosed Ω] {P : Polynomial Ω} (hP : P.Monic) (hdeg : 0 < P.natDegree) (x : Ω) :
    ∃ r ∈ P.roots, ‖x - r‖ ^ P.natDegree ≤ ‖P.eval x‖ := by
  have hcard : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod : P.eval x = (P.roots.map (fun r => x - r)).prod := by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP hcard]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp
  have hne : P.roots ≠ 0 := by
    intro h; rw [h, Multiset.card_zero] at hcard; omega
  obtain ⟨r, hr, hmin⟩ := Multiset.exists_min_image (fun r => ‖x - r‖) hne
  refine ⟨r, hr, ?_⟩
  rw [hprod, ← hcard]
  have h1 : ‖x - r‖₊ ^ (P.roots.map (fun r => ‖x - r‖₊)).card ≤ (P.roots.map (fun r => ‖x - r‖₊)).prod := by
    apply Multiset.pow_card_le_prod
    intro y hy
    obtain ⟨r', hr', rfl⟩ := Multiset.mem_map.1 hy
    exact hmin r' hr'
  have h2 : (P.roots.map (fun r => ‖x - r‖₊)).prod = ‖(P.roots.map (fun r => x - r)).prod‖₊ := by
    rw [show (fun r => ‖x - r‖₊) = (fun y => ‖y‖₊) ∘ (fun r => x - r) from rfl, ← Multiset.map_map]
    exact (map_multiset_prod (nnnormHom : Ω →*₀ NNReal) _).symm
  rw [Multiset.card_map, h2] at h1
  exact_mod_cast h1

lemma norm_eval_map_sub_eval_map_le {R : Type*} [CommRing R] (P : Polynomial R) (χ χ' : R →+* Ω) (x : Ω) :
    ‖(P.map χ).eval x - (P.map χ').eval x‖ ≤
      ∑ k ∈ Finset.range (P.natDegree + 1), ‖χ (P.coeff k) - χ' (P.coeff k)‖ * ‖x‖ ^ k := by
  rw [eval_eq_sum_range' (n := P.natDegree + 1) (Nat.lt_succ_of_le (natDegree_map_le)),
    eval_eq_sum_range' (n := P.natDegree + 1) (Nat.lt_succ_of_le (natDegree_map_le)),
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [coeff_map, coeff_map, ← sub_mul, norm_mul, norm_pow]

lemma map_aeval_eq_eval_map {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] (χ : Q →+* Ω) (χR : R →+* Ω)
    (hχ : χ.comp (algebraMap R Q) = χR) (P : Polynomial R) (x : Q) :
    χ (aeval x P) = (P.map χR).eval (χ x) := by
  rw [aeval_def, hom_eval₂, hχ, eval_map]

lemma exists_isMaximal_of_eval_map_minpoly_eq_zero {R Q : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing Q] [IsDomain Q]
    [Algebra R Q] [Module.IsTorsionFree R Q] [Algebra.IsIntegral R Q] (χR : R →+* Ω) (cst : Ω → R)
    (hcst : ∀ c, χR (cst c) = c) (x : Q) (ρ : Ω) (hρ : ((minpoly R x).map χR).eval ρ = 0) :
    ∃ N : Ideal Q, N.IsMaximal ∧ (∀ r : R, algebraMap R Q r - algebraMap R Q (cst (χR r)) ∈ N) ∧
      x - algebraMap R Q (cst ρ) ∈ N := by
  have hx : IsIntegral R x := Algebra.IsIntegral.isIntegral x
  set B := Algebra.adjoin R ({x} : Set Q)
  let e := minpoly.equivAdjoin hx
  have hρ' : (minpoly R x).eval₂ χR ρ = 0 := by rwa [← eval_map]
  let χ₀ : AdjoinRoot (minpoly R x) →+* Ω := AdjoinRoot.lift χR ρ hρ'
  let χ₁ : B →+* Ω := χ₀.comp (e.symm : B →+* AdjoinRoot (minpoly R x))
  have hχ₁R : ∀ r : R, χ₁ (algebraMap R B r) = χR r := by
    intro r
    simp only [χ₁, RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.commutes, χ₀]
    rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  have hχ₁x : χ₁ ⟨x, Algebra.self_mem_adjoin_singleton R x⟩ = ρ := by
    have : e.symm ⟨x, Algebra.self_mem_adjoin_singleton R x⟩ = AdjoinRoot.root (minpoly R x) := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      show x = ((AdjoinRoot.Minpoly.toAdjoin R x (AdjoinRoot.root (minpoly R x)) : Q))
      rw [← AdjoinRoot.mk_X, AdjoinRoot.Minpoly.coe_toAdjoin_mk_X]
    simp only [χ₁, RingHom.comp_apply, RingHom.coe_coe, this, χ₀, AdjoinRoot.lift_root]
  have hsurj : Function.Surjective χ₁ := fun c => ⟨algebraMap R B (cst c), by rw [hχ₁R, hcst]⟩
  haveI hn : (RingHom.ker χ₁).IsMaximal := RingHom.ker_isMaximal_of_surjective χ₁ hsurj
  haveI : Algebra.IsIntegral B Q := Algebra.IsIntegral.tower_top R
  obtain ⟨N, hNmax, hN⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Q) (RingHom.ker χ₁)
    (by
      intro b hb
      rw [RingHom.mem_ker] at hb
      have hb0 : b = 0 := Subtype.ext hb
      rw [hb0]; exact Ideal.zero_mem _)
  refine ⟨N, hNmax, fun r => ?_, ?_⟩
  · have hmem : algebraMap R B r - algebraMap R B (cst (χR r)) ∈ RingHom.ker χ₁ := by
      rw [RingHom.mem_ker, map_sub, hχ₁R, hχ₁R, hcst, sub_self]
    rw [← hN, Ideal.mem_comap, map_sub, ← IsScalarTower.algebraMap_apply R B Q,
      ← IsScalarTower.algebraMap_apply R B Q] at hmem
    exact hmem
  · have hmem : (⟨x, Algebra.self_mem_adjoin_singleton R x⟩ : B) - algebraMap R B (cst ρ) ∈ RingHom.ker χ₁ := by
      rw [RingHom.mem_ker, map_sub, hχ₁R, hχ₁x, hcst, sub_self]
    rw [← hN, Ideal.mem_comap, map_sub, ← IsScalarTower.algebraMap_apply R B Q] at hmem
    exact hmem

end

section

lemma tendsto_eval_of_tendsto (hLip : EvalLipschitzBoundNonneg F₁) {a : ℕ} {f : MvPowerSeries (Fin a) Ω} (hf : MemSubstSeries F₁ f)
    {τ : Fin a → Ω} (hτ : τ ∈ OpenUnitPolydisc a) {τs : ℕ → Fin a → Ω} (hτs : ∀ n, τs n ∈ OpenUnitPolydisc a)
    (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ i, ‖τs n i - τ i‖ < ε) :
    Tendsto (fun n => eval f (τs n)) atTop (𝓝 (eval f τ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_pos_norm_eval_sub_eval_lt hLip hf hτ hε
  obtain ⟨N, hN⟩ := hc δ hδ
  exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact h _ (hτs n) (hN n hn)⟩

lemma eval_eq_of_frequently_near_of_tendsto (hLip : EvalLipschitzBoundNonneg F₁) {a : ℕ} {f : MvPowerSeries (Fin a) Ω} (hf : MemSubstSeries F₁ f)
    {t : Fin a → Ω} (ht : t ∈ OpenUnitPolydisc a) {zs : ℕ → Fin a → Ω} (hzs : ∀ n, zs n ∈ OpenUnitPolydisc a)
    (hcl : ∀ δ > 0, ∀ N, ∃ n ≥ N, ∀ i, ‖zs n i - t i‖ < δ) {vs : ℕ → Ω} {v : Ω}
    (hv : Tendsto vs atTop (𝓝 v)) (hfv : ∀ n, eval f (zs n) = vs n) : eval f t = v := by
  by_contra hne
  have hκ : 0 < ‖eval f t - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨δ, hδ, h⟩ := exists_pos_norm_eval_sub_eval_lt hLip hf ht (half_pos hκ)
  rw [Metric.tendsto_atTop] at hv
  obtain ⟨N, hN⟩ := hv _ (half_pos hκ)
  obtain ⟨n, hn, hd⟩ := hcl δ hδ N
  have h1 := h _ (hzs n) hd
  have h2 := hN n hn
  rw [dist_eq_norm] at h2
  rw [hfv] at h1
  have h3 : ‖eval f t - v‖ ≤ ‖vs n - eval f t‖ + ‖vs n - v‖ := by
    calc ‖eval f t - v‖ = ‖-(vs n - eval f t) + (vs n - v)‖ := by congr 1; ring
      _ ≤ ‖-(vs n - eval f t)‖ + ‖vs n - v‖ := norm_add_le _ _
      _ = _ := by rw [norm_neg]
  linarith

lemma tendsto_norm_eval_map_sub_eval_map {R : Type*} [CommRing R] (P : Polynomial R) (χs : ℕ → R →+* Ω) (χ : R →+* Ω)
    (hχ : ∀ c, Tendsto (fun n => χs n c) atTop (𝓝 (χ c))) (B : ℝ) (xs : ℕ → Ω)
    (hB : ∀ n, ‖xs n‖ ≤ B) :
    Tendsto (fun n => ‖(P.map (χs n)).eval (xs n) - (P.map χ).eval (xs n)‖) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hlim : Tendsto (fun n => ∑ k ∈ Finset.range (P.natDegree + 1),
      ‖χs n (P.coeff k) - χ (P.coeff k)‖ * B ^ k) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ k ∈ Finset.range (P.natDegree + 1), 0 * B ^ k by simp]
    refine tendsto_finsetSum _ fun k _ => Tendsto.mul_const _ ?_
    exact (tendsto_iff_norm_sub_tendsto_zero.1 (hχ (P.coeff k)))
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  refine (norm_eval_map_sub_eval_map_le P (χs n) χ (xs n)).trans (Finset.sum_le_sum fun k _ => ?_)
  gcongr
  exact hB n

lemma tendsto_of_norm_sub_pow_le {xs : ℕ → Ω} {x : Ω} {es : ℕ → ℝ} {D : ℕ} (hD : 0 < D)
    (he : Tendsto es atTop (𝓝 0)) (h : ∀ n, ‖x - xs n‖ ^ D ≤ es n) : Tendsto xs atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (he.eventually (gt_mem_nhds (pow_pos hε D)))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_pow_lt_pow_left₀ D hε.le ((h n).trans_lt (hN n hn))

end

set_option maxHeartbeats 1600000 in
lemma posHasDimNoIsolatedZero_of_integrallyClosed [IsUltrametricDist Ω] [IsAlgClosed Ω] (hS : SubstSeriesIsSubring F₁) (hC : ContainsConstantsAndVariables F₁)
    (hEv : EvalSummableRingHom F₁) (hLip : EvalLipschitzBoundNonneg F₁) (hLin : LinearSubstPreserves F₁) (hMax : MaximalIdealsEvalKernels hS)
    (hNorm : SubstSeriesIntegrallyClosed hS) : PosHasDimNoIsolatedZero hS := by
  classical
  intro a q d hq hdim hd z₀ hiso
  obtain ⟨hz₀q, δ₀, hδ₀, hiso⟩ := hiso
  have hz₀ : z₀ ∈ idealZeroLocus hS q := hz₀q
  rw [mem_idealZeroLocus] at hz₀
  obtain ⟨hdle, A, hA, hinj, s, hspan⟩ := hdim
  set φ₀ := linearChangeInclRingHom hS hLin hdle A hA with hφ₀
  letI : Algebra (substSeries F₁ hS d) (substSeries F₁ hS a ⧸ q) := ((Ideal.Quotient.mk q).comp φ₀).toAlgebra
  haveI : IsDomain (MvPowerSeries (Fin d) Ω) := NoZeroDivisors.to_isDomain _
  haveI : IsDomain (substSeries F₁ hS d) := inferInstance
  have hinj' : Function.Injective (algebraMap (substSeries F₁ hS d) (substSeries F₁ hS a ⧸ q)) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hg
    exact Subtype.ext (hinj g g.2 (φ₀ g) rfl hg)
  haveI : FaithfulSMul (substSeries F₁ hS d) (substSeries F₁ hS a ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj'
  haveI : Module.IsTorsionFree (substSeries F₁ hS d) (substSeries F₁ hS a ⧸ q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj'
  haveI : Module.Finite (substSeries F₁ hS d) (substSeries F₁ hS a ⧸ q) := finite_of_forall_sub_sum_mem φ₀ q s (fun f => by
    obtain ⟨c, y, hc, hy, hmem⟩ := hspan f
    refine ⟨fun x => ⟨c x, hc x⟩, ?_⟩
    have e : ∑ x ∈ s, φ₀ ⟨c x, hc x⟩ * x = ∑ x ∈ s, y x * x := Finset.sum_congr rfl fun x _ => by
      rw [show φ₀ ⟨c x, hc x⟩ = y x from Subtype.ext (hy x).symm]
    show f - ∑ x ∈ s, φ₀ ⟨c x, hc x⟩ * x ∈ q
    rw [e]; exact hmem)
  haveI : IsIntegrallyClosed (substSeries F₁ hS d) := hNorm d
  let cst : Ω → substSeries F₁ hS d := fun c => ⟨MvPowerSeries.C c, memSubstSeries_C hS c⟩
  have hcst : ∀ {τ : Fin d → Ω} (hτ : τ ∈ OpenUnitPolydisc d) (c : Ω), evalRingHom hS hEv hτ (cst c) = c :=
    fun hτ c => (hEv d _ hτ).2.2.2.1 c
  have hφcst : ∀ {z : Fin a → Ω} (hz : z ∈ OpenUnitPolydisc a) (c : Ω),
      eval ((φ₀ (cst c) : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) z = c := by
    intro z hz c
    rw [coe_linearChangeInclRingHom, linearChangeInclAlgHom_C]; exact (hEv a z hz).2.2.2.1 c
  let Over : (Fin a → Ω) → (Fin d → Ω) → Prop := fun z τ => ∀ g : substSeries F₁ hS d,
    eval ((φ₀ g : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) z = eval (g : MvPowerSeries (Fin d) Ω) τ
  let Good : (Fin a → Ω) → Prop := fun z =>
    z ∈ OpenUnitPolydisc a ∧ ∀ f : substSeries F₁ hS a, f ∈ q → eval (f : MvPowerSeries (Fin a) Ω) z = 0
  have hK1 : ∀ {z : Fin a → Ω} {τ : Fin d → Ω} (hz : Good z) (hτ : τ ∈ OpenUnitPolydisc d), Over z τ →
      ∀ f : substSeries F₁ hS a, ((minpoly (substSeries F₁ hS d) (Ideal.Quotient.mk q f)).map (evalRingHom hS hEv hτ)).eval
        (eval (f : MvPowerSeries (Fin a) Ω) z) = 0 := by
    intro z τ hz hτ hov f
    let χ : (substSeries F₁ hS a ⧸ q) →+* Ω := Ideal.Quotient.lift q (evalRingHom hS hEv hz.1) (fun f hf => hz.2 f hf)
    have hχf : ∀ f, χ (Ideal.Quotient.mk q f) = eval (f : MvPowerSeries (Fin a) Ω) z := fun f => rfl
    have hcomp : χ.comp (algebraMap (substSeries F₁ hS d) (substSeries F₁ hS a ⧸ q)) = evalRingHom hS hEv hτ := by
      refine RingHom.ext fun g => ?_
      show χ (Ideal.Quotient.mk q (φ₀ g)) = _
      rw [hχf]; exact hov g
    rw [← hχf, ← map_aeval_eq_eval_map χ _ hcomp, minpoly.aeval, map_zero]
  have hK0 : ∀ {z : Fin a → Ω} {τ : Fin d → Ω} (hz : z ∈ OpenUnitPolydisc a) (hτ : τ ∈ OpenUnitPolydisc d),
      (∀ g : substSeries F₁ hS d, eval (g : MvPowerSeries (Fin d) Ω) τ = 0 →
        eval ((φ₀ g : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) z = 0) → Over z τ := by
    intro z τ hz hτ h g
    have h1 := h (g - cst (evalRingHom hS hEv hτ g)) (by
      change evalRingHom hS hEv hτ (g - cst _) = 0; rw [map_sub, hcst, sub_self])
    change evalRingHom hS hEv hz (φ₀ (g - cst _)) = 0 at h1
    rw [map_sub, map_sub, sub_eq_zero] at h1
    exact h1.trans (hφcst hz _)
  have hK2 : ∀ {τ : Fin d → Ω} (hτ : τ ∈ OpenUnitPolydisc d) (f : substSeries F₁ hS a) (ρ : Ω),
      ((minpoly (substSeries F₁ hS d) (Ideal.Quotient.mk q f)).map (evalRingHom hS hEv hτ)).eval ρ = 0 →
      ∃ z, Good z ∧ Over z τ ∧ eval (f : MvPowerSeries (Fin a) Ω) z = ρ := by
    intro τ hτ f ρ hρ
    obtain ⟨N, hNmax, hNr, hNx⟩ :=
      exists_isMaximal_of_eval_map_minpoly_eq_zero (evalRingHom hS hEv hτ) cst (hcst hτ) (Ideal.Quotient.mk q f) ρ hρ
    haveI := hNmax
    have hmax : (N.comap (Ideal.Quotient.mk q)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨z, hz, hzm⟩ := (hMax a).1 _ hmax
    have hmem : ∀ f' : substSeries F₁ hS a, Ideal.Quotient.mk q f' ∈ N → eval (f' : MvPowerSeries (Fin a) Ω) z = 0 :=
      fun f' hf' => (hzm f').1 hf'
    refine ⟨z, ⟨hz, fun f' hf' => hmem f' (by rw [Ideal.Quotient.eq_zero_iff_mem.2 hf']; exact N.zero_mem)⟩,
      fun g => ?_, ?_⟩
    · have h1 := hmem (φ₀ g - φ₀ (cst (evalRingHom hS hEv hτ g))) (by rw [map_sub]; exact hNr g)
      rw [← evalRingHom_apply hS hEv hz, map_sub, sub_eq_zero, evalRingHom_apply, evalRingHom_apply, hφcst hz] at h1
      exact h1
    · have h1 := hmem (f - φ₀ (cst ρ)) (by rw [map_sub]; exact hNx)
      rw [← evalRingHom_apply hS hEv hz, map_sub, sub_eq_zero, evalRingHom_apply, evalRingHom_apply, hφcst hz] at h1
      exact h1
  have hm0max : (RingHom.ker ((evalRingHom hS hEv hz₀.1).comp φ₀)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨cst c, hφcst hz₀.1 c⟩
  obtain ⟨τ₀, hτ₀, hτ₀m⟩ := (hMax d).1 _ hm0max
  have hov0 : Over z₀ τ₀ := hK0 hz₀.1 hτ₀ (fun g hg => RingHom.mem_ker.1 ((hτ₀m g).2 hg))
  let Pm : substSeries F₁ hS a → Polynomial (substSeries F₁ hS d) := fun f => minpoly (substSeries F₁ hS d) (Ideal.Quotient.mk q f)
  have hint : ∀ f : substSeries F₁ hS a, IsIntegral (substSeries F₁ hS d) (Ideal.Quotient.mk q f) :=
    fun f => Algebra.IsIntegral.isIntegral _
  have hmon : ∀ (f : substSeries F₁ hS a) {τ : Fin d → Ω} (hτ : τ ∈ OpenUnitPolydisc d), ((Pm f).map (evalRingHom hS hEv hτ)).Monic :=
    fun f τ hτ => (minpoly.monic (hint f)).map _
  have hdeg : ∀ (f : substSeries F₁ hS a) {τ : Fin d → Ω} (hτ : τ ∈ OpenUnitPolydisc d),
      ((Pm f).map (evalRingHom hS hEv hτ)).natDegree = (Pm f).natDegree :=
    fun f τ hτ => (minpoly.monic (hint f)).natDegree_map _
  have hdpos : ∀ f : substSeries F₁ hS a, 0 < (Pm f).natDegree := fun f => minpoly.natDegree_pos (hint f)
  let Xa : Fin a → substSeries F₁ hS a := fun i => ⟨MvPowerSeries.X i, memSubstSeries_X hC i⟩
  have hXa : ∀ {z : Fin a → Ω} (hz : z ∈ OpenUnitPolydisc a) (i : Fin a),
      eval ((Xa i : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) z = z i := fun hz i => (hEv a _ hz).2.2.2.2 i
  let T : Finset (Fin a → Ω) :=
    Fintype.piFinset fun i => ((Pm (Xa i)).map (evalRingHom hS hEv hτ₀)).roots.toFinset
  let Fib : Set (Fin a → Ω) := {z | Good z ∧ Over z τ₀}
  have hFibT : Fib ⊆ T := by
    intro z hz
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hmon _ hτ₀).ne_zero, Polynomial.IsRoot.def]
    have := hK1 hz.1 hτ₀ hz.2 (Xa i)
    rwa [hXa hz.1.1] at this
  have hFib : Fib.Finite := (T.finite_toSet).subset hFibT
  let Fib' := hFib.toFinset.erase z₀
  have hsep : ∀ z' ∈ Fib', ∃ j, z' j ≠ z₀ j := fun z' hz' => Function.ne_iff.1 (Finset.ne_of_mem_erase hz')
  choose jj hjj using hsep
  let g : substSeries F₁ hS a := ∏ z' ∈ Fib'.attach, XSubC hS hC (jj z'.1 z'.2) (z'.1 (jj z'.1 z'.2))
  have hgev : ∀ {z : Fin a → Ω} (hz : z ∈ OpenUnitPolydisc a),
      eval ((g : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) z =
        ∏ z' ∈ Fib'.attach, (z (jj z'.1 z'.2) - z'.1 (jj z'.1 z'.2)) := by
    intro z hz
    rw [← evalRingHom_apply hS hEv hz, map_prod]
    exact Finset.prod_congr rfl fun z' _ => evalRingHom_XSubC hS hC hEv _ _ hz
  have hg0 : eval ((g : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) z₀ ≠ 0 := by
    rw [hgev hz₀.1, Finset.prod_ne_zero_iff]
    intro z' _; exact sub_ne_zero.2 (hjj z'.1 z'.2).symm
  have hgF : ∀ z' ∈ Fib, z' ≠ z₀ → eval ((g : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) z' = 0 := by
    intro z' hz' hne
    rw [hgev hz'.1.1]
    exact Finset.prod_eq_zero (i := ⟨z', Finset.mem_erase.2 ⟨hne, hFib.mem_toFinset.2 hz'⟩⟩)
      (Finset.mem_attach _ _) (sub_self _)
  let i0 : Fin d := ⟨0, hd⟩
  choose ε hε0 hε1 using fun n : ℕ =>
    NormedField.exists_norm_lt Ω (show (0 : ℝ) < min (1 / ((n : ℝ) + 1)) 1 by positivity)
  let τs : ℕ → Fin d → Ω := fun n => Function.update τ₀ i0 (τ₀ i0 + ε n)
  have hτs : ∀ n, τs n ∈ OpenUnitPolydisc d := fun n => update_add_mem_openUnitPolydisc hτ₀ i0 ((hε1 n).trans_le (min_le_right _ _))
  have hτc : ∀ η > 0, ∃ N, ∀ n ≥ N, ∀ i, ‖τs n i - τ₀ i‖ < η := by
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun n hn i => ?_⟩
    by_cases hi : i = i0
    · rw [hi]
      simp only [τs, Function.update_self, add_sub_cancel_left]
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact ((hε1 n).trans_le (min_le_left _ _)).trans_le h1 |>.trans hN
    · simp only [τs, Function.update_of_ne hi, sub_self, norm_zero]; exact hη
  have hcoef : ∀ c : substSeries F₁ hS d, Tendsto (fun n => evalRingHom hS hEv (hτs n) c) atTop (𝓝 (evalRingHom hS hEv hτ₀ c)) :=
    fun c => tendsto_eval_of_tendsto hLip c.2 hτ₀ hτs hτc
  set x₀ := eval ((g : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) z₀ with hx₀
  have hx₀root : ((Pm g).map (evalRingHom hS hEv hτ₀)).eval x₀ = 0 := hK1 hz₀ hτ₀ hov0 g
  have hρ : ∀ n, ∃ ρ, ((Pm g).map (evalRingHom hS hEv (hτs n))).eval ρ = 0 ∧
      ‖x₀ - ρ‖ ^ (Pm g).natDegree ≤ ‖((Pm g).map (evalRingHom hS hEv (hτs n))).eval x₀‖ := by
    intro n
    obtain ⟨r, hr, hle⟩ := exists_mem_roots_norm_sub_pow_le (hmon g (hτs n)) (by rw [hdeg]; exact hdpos g) x₀
    rw [hdeg] at hle
    exact ⟨r, (Polynomial.mem_roots (hmon g (hτs n)).ne_zero).1 hr, hle⟩
  choose ρ hρroot hρle using hρ
  have hρlim : Tendsto ρ atTop (𝓝 x₀) := by
    have hs := tendsto_norm_eval_map_sub_eval_map (Pm g) (fun n => evalRingHom hS hEv (hτs n)) (evalRingHom hS hEv hτ₀) hcoef ‖x₀‖
      (fun _ => x₀) (fun _ => le_rfl)
    simp only [hx₀root, sub_zero] at hs
    exact tendsto_of_norm_sub_pow_le (hdpos g) hs hρle
  choose zs hzsG hzsO hzsg using fun n => hK2 (hτs n) g (ρ n) (hρroot n)
  have hzD : ∀ n, zs n ∈ OpenUnitPolydisc a := fun n => (hzsG n).1
  let Xd : substSeries F₁ hS d := ⟨MvPowerSeries.X i0, memSubstSeries_X hC i0⟩
  have hzs_ne : ∀ n, zs n ≠ z₀ := by
    intro n heq
    have h1 := hzsO n Xd
    have h2 := hov0 Xd
    rw [heq, h2, (hEv d _ hτ₀).2.2.2.2 i0, (hEv d _ (hτs n)).2.2.2.2 i0] at h1
    simp only [τs, Function.update_self, left_eq_add] at h1
    exact (norm_pos_iff.1 (hε0 n)) h1
  have hroot_disc : ∀ (i : Fin a) (r : Ω), r ∈ ((Pm (Xa i)).map (evalRingHom hS hEv hτ₀)).roots → ‖r‖ < 1 := by
    intro i r hr
    obtain ⟨z, hz, -, hzr⟩ := hK2 hτ₀ (Xa i) r ((Polynomial.mem_roots (hmon _ hτ₀).ne_zero).1 hr)
    rw [hXa hz.1] at hzr
    rw [← hzr]; exact hz.1 i
  have hnotcl : ∀ t ∈ T, t ≠ z₀ → ∃ δ > 0, ∀ᶠ n in atTop, ¬ ∀ i, ‖zs n i - t i‖ < δ := by
    intro t ht htne
    by_contra hcon
    push_neg at hcon
    have hcl : ∀ δ > 0, ∀ N, ∃ n ≥ N, ∀ i, ‖zs n i - t i‖ < δ :=
      fun δ hδ N => Filter.frequently_atTop.1 (hcon δ hδ) N
    have htD : t ∈ OpenUnitPolydisc a := by
      intro i
      rw [Fintype.mem_piFinset] at ht
      exact hroot_disc i (t i) (Multiset.mem_toFinset.1 (ht i))
    have htG : Good t := ⟨htD, fun f hf =>
      eval_eq_of_frequently_near_of_tendsto hLip f.2 htD hzD hcl tendsto_const_nhds (fun n => (hzsG n).2 f hf)⟩
    have htO : Over t τ₀ := fun g' =>
      eval_eq_of_frequently_near_of_tendsto hLip (φ₀ g').2 htD hzD hcl (hcoef g') (fun n => hzsO n g')
    have htg : eval ((g : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) t = x₀ :=
      eval_eq_of_frequently_near_of_tendsto hLip g.2 htD hzD hcl hρlim hzsg
    exact hg0 (htg.symm.trans (hgF t ⟨htG, htO⟩ htne))
  let T' := T.erase z₀
  obtain ⟨δ, hδ, hT'⟩ := exists_pos_forall_mem_finset T'
    (fun t δ => ∀ᶠ n in atTop, ¬ ∀ i, ‖zs n i - t i‖ < δ)
    (fun t δ δ' _ hle h => h.mono fun n hn hcon => hn fun i => (hcon i).trans_le hle)
    (fun t ht => hnotcl t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht))
  have hev1 : ∀ᶠ n in atTop, ∀ t ∈ T', ¬ ∀ i, ‖zs n i - t i‖ < δ :=
    (Filter.eventually_all_finset T').2 hT'
  have hev2 : ∀ᶠ n in atTop, ∀ i, ∃ r ∈ ((Pm (Xa i)).map (evalRingHom hS hEv hτ₀)).roots,
      ‖zs n i - r‖ < min δ δ₀ := by
    rw [Filter.eventually_all]
    intro i
    have hsmall := tendsto_norm_eval_map_sub_eval_map (Pm (Xa i)) (fun n => evalRingHom hS hEv (hτs n)) (evalRingHom hS hEv hτ₀) hcoef 1
      (fun n => zs n i) (fun n => (hzD n i).le)
    have hzero : ∀ n, ((Pm (Xa i)).map (evalRingHom hS hEv (hτs n))).eval (zs n i) = 0 := fun n => by
      have := hK1 (hzsG n) (hτs n) (hzsO n) (Xa i)
      rwa [hXa (hzD n)] at this
    have hpos : 0 < (min δ δ₀) ^ (Pm (Xa i)).natDegree := pow_pos (lt_min hδ hδ₀) _
    filter_upwards [hsmall.eventually (gt_mem_nhds hpos)] with n hn
    obtain ⟨r, hr, hle⟩ := exists_mem_roots_norm_sub_pow_le (hmon (Xa i) hτ₀) (by rw [hdeg]; exact hdpos _) (zs n i)
    rw [hdeg] at hle
    rw [hzero n, zero_sub, norm_neg] at hn
    exact ⟨r, hr, lt_of_pow_lt_pow_left₀ _ (lt_min hδ hδ₀).le (hle.trans_lt hn)⟩
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  choose r hr hrd using hn2
  have hrT : r ∈ T := by
    rw [Fintype.mem_piFinset]; intro i; exact Multiset.mem_toFinset.2 (hr i)
  by_cases hrz : r = z₀
  · subst hrz
    refine hzs_ne n (hiso (zs n) ?_ fun i => (hrd i).trans_le (min_le_right _ _))
    show zs n ∈ idealZeroLocus hS q
    rw [mem_idealZeroLocus]; exact hzsG n
  · exact hn1 r (Finset.mem_erase.2 ⟨hrz, hrT⟩) (fun i => (hrd i).trans_le (min_le_left _ _))

end SubstSeries.IsolatedZeros

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.IsolatedZeros in
theorem zeroLocusPropertiesOfRingProperties_of_isCoefficientField {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
    [IsAlgClosed Ω] {F₁ : Subfield Ω} (hF : IsCoefficientField F₁) : ZeroLocusPropertiesOfRingProperties F₁ := by
  intro hS hB hM
  obtain ⟨hC, -, hEv, -, -, -, -, -, -⟩ := hB
  obtain ⟨hN, -, -, -, hMax, -, -⟩ := hM
  constructor
  · intro a I
    haveI := hN a
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
    refine ⟨hfin.toFinset, fun p hp => ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset] at hp; exact ⟨hp.1.1, hp.1.2⟩
    · ext z; constructor
      · intro hz; rw [mem_idealZeroLocus] at hz
        obtain ⟨m, hmax, hm⟩ := (hMax a).2 z hz.1
        have hIm : I ≤ m := fun f hf => (hm f).2 (hz.2 f hf)
        obtain ⟨p, hp, hpm⟩ := Ideal.exists_minimalPrimes_le hIm
        simp only [Set.mem_iUnion]
        refine ⟨p, by simpa using hp, ?_⟩
        rw [mem_idealZeroLocus]; exact ⟨hz.1, fun f hf => (hm f).1 (hpm hf)⟩
      · intro hz; simp only [Set.mem_iUnion] at hz
        obtain ⟨p, hp, hz⟩ := hz
        rw [Set.Finite.mem_toFinset] at hp
        rw [mem_idealZeroLocus] at hz ⊢
        exact ⟨hz.1, fun f hf => hz.2 f (hp.1.2 hf)⟩
  · intro a q z z' hq hz hz' hne hmax
    obtain ⟨w, hw, hm⟩ := (hMax a).1 q hmax
    rw [mem_idealZeroLocus] at hz hz'
    exact hne ((eq_of_forall_mem_evalKernel_eval_eq_zero hS hC hEv hw hz.1 q hm hz.2).trans (eq_of_forall_mem_evalKernel_eval_eq_zero hS hC hEv hw hz'.1 q hm hz'.2).symm)

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.IsolatedZeros in
theorem hasDimTwoCutNoIsolatedZeroOfRingProperties_of_isCoefficientField {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
    [IsAlgClosed Ω] {F₁ : Subfield Ω} (hF : IsCoefficientField F₁) : HasDimTwoCutNoIsolatedZeroOfRingProperties F₁ := by
  intro hS hB hM hP
  obtain ⟨hC, -, hEv, hLip, -, -, -, -, hLin⟩ := hB
  obtain ⟨hN, hFO, -, hD0, hMax, hNorm, -⟩ := hM
  exact hasDimTwoCutNoIsolatedZero_of_integrallyClosed hS hC hEv hLip hLin hN hFO hD0 hMax hNorm hP

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.IsolatedZeros in
theorem isolatedZerosFiniteOfRingProperties_of_isCoefficientField {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
    [IsAlgClosed Ω] {F₁ : Subfield Ω} (hF : IsCoefficientField F₁) : IsolatedZerosFiniteOfRingProperties F₁ := by
  intro hS hB hM
  obtain ⟨hC, -, hEv, hLip, -, -, -, -, hLin⟩ := hB
  obtain ⟨hN, hFO, -, hD0, hMax, hNorm, -⟩ := hM
  have hP : PosHasDimNoIsolatedZero hS := posHasDimNoIsolatedZero_of_integrallyClosed hS hC hEv hLip hLin hMax hNorm
  exact ⟨isolatedZerosFinite_of_posHasDimNoIsolatedZero hS hC hEv hN hFO hD0 hMax hP, hP⟩

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
