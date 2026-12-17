import Foliation.Curves.LocalToGlobal.ParameterChoice
import Foliation.Curves.LocalToGlobal.NormalisedDataStatement

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing Local.Derivations LocalToGlobal

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [Field E] [Algebra k E]

theorem isKummerNormalizedSetting_of_regular_gradedRing (S0 : StrictHenselianSetting k Ω E) [IsRegularLocalRing S0.kummerNormalization]
    {Ξ : Type u} [AddCommGroup Ξ] [DecidableEq Ξ] [Fintype Ξ] (𝒜 : Ξ → AddSubgroup S0.kummerNormalization) [GradedRing 𝒜]
    (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal S0.kummerNormalization)
    (hr : S0.numRoots ≤ S0.dim) (hmpos : 0 < S0.rootDegree)
    (hG : ∀ i : Fin S0.dim, (i : ℕ) < S0.numRoots → S0.regularParams i ^ S0.rootDegree ∈ S0.localRing)
    (hOeq : (S0.kummerNormalization : Set E) =
      {h | h ∈ IntermediateField.adjoin S0.functionField {v | ∃ i : Fin S0.dim, (i : ℕ) < S0.numRoots ∧ v = S0.regularParams i} ∧
        IsIntegral S0.localRing h})
    (hdimK : ringKrullDim S0.kummerNormalization = S0.dim)
    (hc0 : ∀ l : Fin S0.dim, S0.numRoots ≤ (l : ℕ) → S0.divisorExponent l = 0)
    (hδ : ∀ x ∈ S0.kummerNormalization, S0.normalizedDerivation x ∈ S0.kummerNormalization) (ξ : Ξ)
    (hξ : ∀ χ, ∀ x ∈ 𝒜 χ, restrictDerivationToSubalgebra S0.kummerNormalization S0.normalizedDerivation hδ x ∈ 𝒜 (χ + ξ))
    (u : Fin S0.numRoots → S0.kummerNormalization) (hu_eq : ∀ i, (u i : E) = S0.regularParams (Fin.castLE hr i))
    (χu : Fin S0.numRoots → Ξ) (hu𝒜 : ∀ i, u i ∈ 𝒜 (χu i)) (hu : ∀ i, u i ∈ maximalIdeal S0.kummerNormalization)
    (hli : LinearIndependent (ResidueField S0.kummerNormalization)
      fun i => (maximalIdeal S0.kummerNormalization).toCotangent ⟨u i, hu i⟩)
    (hdim : Module.finrank (ResidueField S0.kummerNormalization) (CotangentSpace S0.kummerNormalization) = S0.dim)
    (a : Fin S0.numRoots → S0.kummerNormalization) (hlogA : ∀ i, restrictDerivationToSubalgebra S0.kummerNormalization S0.normalizedDerivation hδ (u i) = a i * u i)
    (hgood : Statement.RankOne.IsLogCanonical k (restrictDerivationToSubalgebra S0.kummerNormalization S0.normalizedDerivation hδ))
    (hres : ∀ x : S0.kummerNormalization, x ∈ maximalIdeal S0.kummerNormalization ↔ S0.residueEval x = 0)
    (hev_add : ∀ a ∈ S0.kummerNormalization, ∀ b ∈ S0.kummerNormalization, S0.residueEval (a + b) = S0.residueEval a + S0.residueEval b)
    (hev_one : S0.residueEval 1 = 1) (hevKT : ∀ h ∈ S0.kummerNormalization, S0.residueEval h ∈ S0.residueField)
    (hn0 : ∀ i : Fin S0.numRoots, S0.regularParams (Fin.castLE hr i) ≠ 0)
    (h𝒜 : ∀ χ, ∀ x ∈ 𝒜 χ, ∃ c ∈ S0.functionField, ∃ b : Fin S0.dim → ℤ, (∀ i : Fin S0.dim, S0.numRoots ≤ (i : ℕ) → b i = 0) ∧
      (x : E) = c * ∏ i, S0.regularParams i ^ b i) :
    ∃ (n' : Fin S0.dim → E) (ps bl : Fin S0.dim → ℕ) (al : Fin S0.dim → Ω),
      (∀ i : Fin S0.dim, (i : ℕ) < S0.numRoots → n' i = S0.regularParams i) ∧ IsKummerNormalizedSetting (updateParameters S0 n' ps bl al) := by
  classical
  obtain ⟨n', ps, bl, al, hlt, hmem, hhom, hspan, hps0, hblocks, halpha, hlink, hcA, hsS⟩ :=
    exists_isParameterChoice S0 𝒜 hm hc0 hδ ξ hξ hr u hu_eq χu hu𝒜 hu hli hdim a hlogA hgood hres hev_add hev_one hevKT hn0
  have hd := normalizedDerivation_updateParameters S0 hc0 n' hlt ps bl al
  have hset : {v | ∃ i : Fin S0.dim, (i : ℕ) < S0.numRoots ∧ v = n' i} =
      {v | ∃ i : Fin S0.dim, (i : ℕ) < S0.numRoots ∧ v = S0.regularParams i} := by
    ext v
    exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, e.trans (hlt i hi)⟩, fun ⟨i, hi, e⟩ => ⟨i, hi, e.trans (hlt i hi).symm⟩⟩
  refine ⟨n', ps, bl, al, hlt, hr, hmpos, fun i hi => by show n' i ^ S0.rootDegree ∈ S0.localRing; rw [hlt i hi]; exact hG i hi,
    ?_, hmem, ⟨inferInstance, hspan, hdimK⟩, hevKT, ?_, hc0, hps0, ?_, ?_, hblocks, halpha, hlink, hcA, hsS⟩
  · show (S0.kummerNormalization : Set E) = {h | h ∈ IntermediateField.adjoin S0.functionField {v | ∃ i : Fin S0.dim, (i : ℕ) < S0.numRoots ∧ v = n' i} ∧
      IsIntegral S0.localRing h}
    rw [hset]; exact hOeq
  · intro l
    obtain ⟨χ, h, hχ⟩ := hhom l
    obtain ⟨c, hc, b, hb, he⟩ := h𝒜 χ _ hχ
    refine ⟨c, hc, b, hb, ?_⟩
    show n' l = c * ∏ i, n' i ^ b i
    have : ∏ i, n' i ^ b i = ∏ i, S0.regularParams i ^ b i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : (i : ℕ) < S0.numRoots
      · rw [hlt i hi]
      · rw [hb i (by omega), zpow_zero, zpow_zero]
    rw [this]; exact he
  · intro h hh
    show (updateParameters S0 n' ps bl al).normalizedDerivation h ∈ S0.kummerNormalization
    rw [hd]; exact hδ h hh
  · intro i hi
    refine ⟨a ⟨i, hi⟩, (a _).2, ?_⟩
    show (updateParameters S0 n' ps bl al).normalizedDerivation (n' i) = n' i * a ⟨i, hi⟩
    rw [hd, hlt i hi]
    have hi' : Fin.castLE hr ⟨i, hi⟩ = i := Fin.ext rfl
    have := congrArg (fun z : S0.kummerNormalization => (z : E)) (hlogA ⟨i, hi⟩)
    simp only [restrictDerivationToSubalgebra_apply, Subalgebra.coe_mul, hu_eq, hi'] at this
    rw [this, mul_comm]

section DeltaT

variable (S : StrictHenselianSetting k Ω E) [IsLocalRing S.kummerNormalization]

theorem normalizedDerivation_mem_maximalIdeal_Osharp (hδ : ∀ x ∈ S.kummerNormalization, S.normalizedDerivation x ∈ S.kummerNormalization)
    (hres : ∀ x : S.kummerNormalization, x ∈ maximalIdeal S.kummerNormalization ↔ S.residueEval x = 0)
    (hnmem : ∀ l, S.regularParams l ∈ S.kummerNormalization)
    (hspan : Ideal.span {a : S.kummerNormalization | ∃ i, (a : E) = S.regularParams i} = maximalIdeal S.kummerNormalization)
    (hlog : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → ∃ g ∈ S.kummerNormalization, S.normalizedDerivation (S.regularParams i) = S.regularParams i * g)
    (hB : S.NoNonzeroParamResidue) :
    ∀ x ∈ maximalIdeal S.kummerNormalization, restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ x ∈ maximalIdeal S.kummerNormalization := by
  have hnm : ∀ l, (⟨S.regularParams l, hnmem l⟩ : S.kummerNormalization) ∈ maximalIdeal S.kummerNormalization := fun l => by
    rw [← hspan]; exact Ideal.subset_span ⟨l, rfl⟩
  have hgen : ∀ l, restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ ⟨S.regularParams l, hnmem l⟩ ∈ maximalIdeal S.kummerNormalization := by
    intro l
    by_cases hl : (l : ℕ) < S.numRoots
    · obtain ⟨g, hg, he⟩ := hlog l hl
      have : restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ ⟨S.regularParams l, hnmem l⟩ = ⟨S.regularParams l, hnmem l⟩ * ⟨g, hg⟩ :=
        Subtype.ext (by rw [restrictDerivationToSubalgebra_apply]; exact he)
      rw [this]; exact Ideal.mul_mem_right _ _ (hnm l)
    · rw [hres, restrictDerivationToSubalgebra_apply]
      by_contra hne
      exact hB ⟨l, not_lt.mp hl, hne⟩
  intro x hx
  rw [← hspan] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl⟩ := hy
    have : y = ⟨S.regularParams l, hnmem l⟩ := Subtype.ext hl
    rw [this]; exact hgen l
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y hy' hy =>
    have hym : y ∈ maximalIdeal S.kummerNormalization := by rw [← hspan]; exact hy'
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_right _ _ hym)

theorem exists_residueDerivation_of_normalizedDerivation (hδ : ∀ x ∈ S.kummerNormalization, S.normalizedDerivation x ∈ S.kummerNormalization)
    (hres : ∀ x : S.kummerNormalization, x ∈ maximalIdeal S.kummerNormalization ↔ S.residueEval x = 0)
    (hev_add : ∀ a ∈ S.kummerNormalization, ∀ b ∈ S.kummerNormalization, S.residueEval (a + b) = S.residueEval a + S.residueEval b)
    (hev_mul : ∀ a ∈ S.kummerNormalization, ∀ b ∈ S.kummerNormalization, S.residueEval (a * b) = S.residueEval a * S.residueEval b)
    (hev_alg : ∀ c : k, S.residueEval (algebraMap k E c) = algebraMap k Ω c)
    (hevKT : ∀ h ∈ S.kummerNormalization, S.residueEval h ∈ S.residueField) (honto : ∀ a ∈ S.residueField, ∃ h ∈ S.kummerNormalization, S.residueEval h = a)
    (hnmem : ∀ l, S.regularParams l ∈ S.kummerNormalization)
    (hspan : Ideal.span {a : S.kummerNormalization | ∃ i, (a : E) = S.regularParams i} = maximalIdeal S.kummerNormalization)
    (hlog : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → ∃ g ∈ S.kummerNormalization, S.normalizedDerivation (S.regularParams i) = S.regularParams i * g)
    (hB : S.NoNonzeroParamResidue) :
    ∃ δT : Derivation k S.residueField S.residueField, ∀ h ∈ S.kummerNormalization, ∀ x : S.residueField, (x : Ω) = S.residueEval h →
      S.residueEval (S.normalizedDerivation h) = (δT x : Ω) := by
  classical
  have hm := normalizedDerivation_mem_maximalIdeal_Osharp S hδ hres hnmem hspan hlog hB

  have hwd : ∀ h ∈ S.kummerNormalization, ∀ h' ∈ S.kummerNormalization, S.residueEval h = S.residueEval h' → S.residueEval (S.normalizedDerivation h) = S.residueEval (S.normalizedDerivation h') := by
    intro h hh h' hh' he
    have h1 : (⟨h, hh⟩ - ⟨h', hh'⟩ : S.kummerNormalization) ∈ maximalIdeal S.kummerNormalization := by
      rw [hres]
      have := hev_add h hh (-h') (neg_mem hh')
      rw [ev_neg_of_add hev_add hh', he, add_neg_cancel] at this
      simpa [sub_eq_add_neg] using this
    have h2 := hm _ h1
    rw [hres, restrictDerivationToSubalgebra_apply] at h2
    have h3 := hev_add (S.normalizedDerivation h) (hδ h hh) (-S.normalizedDerivation h') (neg_mem (hδ h' hh'))
    rw [ev_neg_of_add hev_add (hδ h' hh')] at h3
    have h4 : S.normalizedDerivation h + -S.normalizedDerivation h' = S.normalizedDerivation ((⟨h, hh⟩ - ⟨h', hh'⟩ : S.kummerNormalization) : E) := by
      simp [sub_eq_add_neg]
    rw [h4, h2] at h3
    linear_combination -h3
  have hpick : ∀ x : S.residueField, ∃ h, h ∈ S.kummerNormalization ∧ S.residueEval h = x := fun x => honto x x.2
  let pk : S.residueField → E := fun x => (hpick x).choose
  have hpk : ∀ x, pk x ∈ S.kummerNormalization ∧ S.residueEval (pk x) = x := fun x => (hpick x).choose_spec
  let F : S.residueField → S.residueField := fun x => ⟨S.residueEval (S.normalizedDerivation (pk x)), hevKT _ (hδ _ (hpk x).1)⟩
  have hF : ∀ h ∈ S.kummerNormalization, ∀ x : S.residueField, (x : Ω) = S.residueEval h → (F x : Ω) = S.residueEval (S.normalizedDerivation h) := by
    intro h hh x hx
    exact hwd _ (hpk x).1 h hh ((hpk x).2.trans hx)
  have hev0 : S.residueEval 0 = 0 := ev_zero_of_add hev_add
  have hO1 : (1 : E) ∈ S.kummerNormalization := one_mem _
  have hev1 : S.residueEval 1 = 1 := by simpa using hev_alg 1
  let δT : Derivation k S.residueField S.residueField :=
    { toFun := F
      map_add' := fun x y => Subtype.ext (by
        rw [hF (pk x + pk y) (add_mem (hpk x).1 (hpk y).1) (x + y)
          (by rw [hev_add _ (hpk x).1 _ (hpk y).1, (hpk x).2, (hpk y).2]; rfl)]
        rw [map_add, hev_add _ (hδ _ (hpk x).1) _ (hδ _ (hpk y).1)]
        rfl)
      map_smul' := fun c x => Subtype.ext (by
        have hc : algebraMap k E c ∈ S.kummerNormalization := S.kummerNormalization.algebraMap_mem c
        rw [hF (algebraMap k E c * pk x) (mul_mem hc (hpk x).1) (c • x)
          (by rw [hev_mul _ hc _ (hpk x).1, hev_alg, (hpk x).2, Algebra.smul_def]; rfl)]
        rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul,
          hev_mul _ hc _ (hδ _ (hpk x).1), hev_alg]
        show _ = ((c • F x : S.residueField) : Ω)
        rw [IntermediateField.coe_smul, Algebra.smul_def])
      map_one_eq_zero' := Subtype.ext (by
        show (F 1 : Ω) = 0
        rw [hF 1 hO1 1 (by rw [hev1]; rfl), Derivation.map_one_eq_zero, hev0])
      leibniz' := fun x y => Subtype.ext (by
        show (F (x * y) : Ω) = (x : Ω) * (F y : Ω) + (y : Ω) * (F x : Ω)
        rw [hF (pk x * pk y) (mul_mem (hpk x).1 (hpk y).1) (x * y)
          (by rw [hev_mul _ (hpk x).1 _ (hpk y).1, (hpk x).2, (hpk y).2]; rfl)]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          hev_add _ (mul_mem (hpk x).1 (hδ _ (hpk y).1)) _ (mul_mem (hpk y).1 (hδ _ (hpk x).1)),
          hev_mul _ (hpk x).1 _ (hδ _ (hpk y).1), hev_mul _ (hpk y).1 _ (hδ _ (hpk x).1), (hpk x).2, (hpk y).2,
          hF (pk y) (hpk y).1 y (hpk y).2.symm, hF (pk x) (hpk x).1 x (hpk x).2.symm]) }
  exact ⟨δT, fun h hh x hx => (hF h hh x hx).symm⟩

end DeltaT

end Foliation.Curves.LocalToGlobal
