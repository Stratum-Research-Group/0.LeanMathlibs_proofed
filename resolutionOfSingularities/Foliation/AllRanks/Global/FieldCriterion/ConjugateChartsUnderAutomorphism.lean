import Foliation.AllRanks.Global.FieldCriterion.EtaleChartPointInputs
import Foliation.AllRanks.Global.KummerCharts.KummerChartAdmissibleCover
import Foliation.Compat.Patching.NormalizedBlowupIntegrallyClosed

noncomputable section

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Stages Classical

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Transport

variable (K : IntermediateField k E)

theorem mem_autImage_iff_symm_mem (σ : E ≃ₐ[K] E) (D : Subalgebra k E) (x : E) : x ∈ autImage K σ D ↔ σ.symm x ∈ D := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    show σ.symm (σ y) ∈ D
    rw [σ.symm_apply_apply]; exact hy
  · intro hx
    exact ⟨σ.symm x, hx, σ.apply_symm_apply x⟩

def autImageSymm (σ : E ≃ₐ[K] E) (D : Subalgebra k E) : autImage K σ D →ₐ[k] D :=
  ((σ.symm.toAlgHom.restrictScalars k).comp (autImage K σ D).val).codRestrict D (fun x => (mem_autImage_iff_symm_mem K σ D x).1 x.2)

def autImageHom (σ : E ≃ₐ[K] E) (D : Subalgebra k E) : D →ₐ[k] autImage K σ D :=
  ((σ.toAlgHom.restrictScalars k).comp D.val).codRestrict (autImage K σ D) (fun x => ⟨x, x.2, rfl⟩)

theorem autImageSymm_surjective (σ : E ≃ₐ[K] E) (D : Subalgebra k E) : Function.Surjective (autImageSymm K σ D) := by
  intro d
  refine ⟨autImageHom K σ D d, Subtype.ext ?_⟩
  show σ.symm (σ (d : E)) = d
  exact σ.symm_apply_apply _

def autImageIdeal (σ : E ≃ₐ[K] E) {D : Subalgebra k E} (I : Ideal D) : Ideal (autImage K σ D) :=
  I.comap (autImageSymm K σ D)

theorem locE_autImage_eq_autImage_locE (σ : E ≃ₐ[K] E) {D : Subalgebra k E} {I : Ideal D} (hI : I.IsPrime) :
    locE (autImage K σ D) (autImageIdeal K σ I) = autImage K σ (locE D I) := by
  have hI' : (autImageIdeal K σ I).IsPrime := Ideal.IsPrime.comap _
  ext x
  unfold locE
  rw [Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hI', mem_autImage_iff_symm_mem, Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hI]
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    refine ⟨autImageSymm K σ D a, autImageSymm K σ D b, hb, ?_⟩
    rw [map_div₀]; rfl
  · rintro ⟨a, b, hb, he⟩
    refine ⟨autImageHom K σ D a, autImageHom K σ D b, ?_, ?_⟩
    · show autImageSymm K σ D (autImageHom K σ D b) ∉ I
      have : autImageSymm K σ D (autImageHom K σ D b) = b := Subtype.ext (σ.symm_apply_apply _)
      rw [this]; exact hb
    · have : x = σ (σ.symm x) := (σ.apply_symm_apply x).symm
      rw [this, he, map_div₀]; rfl

theorem eq_autImageIdeal_comap_autImageHom (σ : E ≃ₐ[K] E) {D : Subalgebra k E} (P : Ideal (autImage K σ D)) :
    P = autImageIdeal K σ (P.comap (autImageHom K σ D)) := by
  ext x
  show x ∈ P ↔ autImageHom K σ D (autImageSymm K σ D x) ∈ P
  have : autImageHom K σ D (autImageSymm K σ D x) = x := Subtype.ext (σ.apply_symm_apply _)
  rw [this]

theorem autImageIdeal_isMaximal (σ : E ≃ₐ[K] E) {D : Subalgebra k E} {I : Ideal D} (hI : I.IsMaximal) :
    (autImageIdeal K σ I).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective _ (autImageSymm_surjective K σ D)

theorem locE_awayE_eq_locE_comap {D : Subalgebra k E} {g : E} (hg : g ∈ D) (hg0 : g ≠ 0) (hle : D ≤ awayE D g)
    {P : Ideal (awayE D g)} (hP : P.IsPrime) :
    locE (awayE D g) P = locE D (P.comap (Subalgebra.inclusion hle)) := by
  have hPc : (P.comap (Subalgebra.inclusion hle)).IsPrime := Ideal.IsPrime.comap _
  have hginv : g⁻¹ ∈ awayE D g := Algebra.subset_adjoin (Or.inr rfl)
  have hgP : (⟨g, hle hg⟩ : awayE D g) ∉ P := by
    intro h
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (1 : awayE D g) = ⟨g, hle hg⟩ * ⟨g⁻¹, hginv⟩ := Subtype.ext (by simp [mul_inv_cancel₀ hg0])
    rw [this]; exact P.mul_mem_right _ h
  ext x
  unfold locE
  rw [Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hP, Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hPc]
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    obtain ⟨a', ha', n, hae⟩ := KummerCharts.exists_eq_div_pow_of_mem_awayIn D g hg hg0 a.2
    obtain ⟨b', hb', m, hbe⟩ := KummerCharts.exists_eq_div_pow_of_mem_awayIn D g hg hg0 b.2
    have hb0 : (b : E) ≠ 0 := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.coe_ne_zero_of_not_mem hb
    have hgn : ∀ j : ℕ, g ^ j ≠ 0 := fun j => pow_ne_zero _ hg0
    have hb'0 : b' ≠ 0 := by
      intro h; apply hb0; rw [hbe, h, zero_div]
    refine ⟨⟨a' * g ^ m, D.mul_mem ha' (D.pow_mem hg m)⟩, ⟨b' * g ^ n, D.mul_mem hb' (D.pow_mem hg n)⟩, ?_, ?_⟩
    · show (⟨b' * g ^ n, _⟩ : awayE D g) ∉ P
      have : (⟨b' * g ^ n, hle (D.mul_mem hb' (D.pow_mem hg n))⟩ : awayE D g) =
          b * ⟨g, hle hg⟩ ^ m * ⟨g, hle hg⟩ ^ n := by
        apply Subtype.ext
        simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
        rw [hbe, div_mul_cancel₀ _ (hgn m)]
      rw [this]
      exact fun h => by
        rcases hP.mem_or_mem h with h1 | h1
        · rcases hP.mem_or_mem h1 with h2 | h2
          · exact hb h2
          · exact hgP (hP.mem_of_pow_mem _ h2)
        · exact hgP (hP.mem_of_pow_mem _ h1)
    · show (a : E) / b = (a' * g ^ m) / (b' * g ^ n)
      rw [hae, hbe]
      field_simp
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨Subalgebra.inclusion hle a, Subalgebra.inclusion hle b, hb, rfl⟩

theorem adjoin_awayE_eq_adjoin {D : Subalgebra k E} {g : E} (hg : g ∈ D) :
    IntermediateField.adjoin k ((awayE D g : Subalgebra k E) : Set E) = IntermediateField.adjoin k (D : Set E) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    have : awayE D g ≤ (IntermediateField.adjoin k (D : Set E)).toSubalgebra := by
      apply Algebra.adjoin_le
      rintro y (hy | hy)
      · exact IntermediateField.subset_adjoin k _ hy
      · rw [Set.mem_singleton_iff.1 hy]
        exact (IntermediateField.adjoin k (D : Set E)).inv_mem (IntermediateField.subset_adjoin k _ hg)
    exact this hx
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact IntermediateField.subset_adjoin k _ (Algebra.subset_adjoin (Or.inl hx))

theorem mem_adjoin_autImage_iff (σ : E ≃ₐ[K] E) (D : Subalgebra k E) (x : E) :
    x ∈ IntermediateField.adjoin k ((autImage K σ D : Subalgebra k E) : Set E) ↔
      σ.symm x ∈ IntermediateField.adjoin k (D : Set E) := by
  have e : ((autImage K σ D : Subalgebra k E) : Set E) = (σ.toAlgHom.restrictScalars k) '' (D : Set E) := by
    unfold autImage; rw [Subalgebra.coe_map]
  rw [e, ← IntermediateField.adjoin_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    show σ.symm (σ y) ∈ _
    rw [σ.symm_apply_apply]; exact hy
  · intro hx
    exact ⟨σ.symm x, hx, σ.apply_symm_apply x⟩

theorem symm_apply_toE_eq (σ : E ≃ₐ[K] E) (R : Subalgebra k K) (t : Statement.mapToExtension K R) : σ.symm (t : E) = t := by
  obtain ⟨r, -, hr⟩ := Subalgebra.mem_map.1 t.2
  rw [← hr]; exact σ.symm.commutes r

theorem aut_apply_of_mem_toE (σ : E ≃ₐ[K] E) (R : Subalgebra k K) {t : E} (ht : t ∈ Statement.mapToExtension K R) : σ t = t := by
  obtain ⟨r, -, hr⟩ := Subalgebra.mem_map.1 ht
  rw [← hr]; exact σ.commutes r

def autSymmOverPoint (σ : E ≃ₐ[K] E) (R : Subalgebra k K) : E →ₐ[Statement.mapToExtension K R] E :=
  { (σ.symm.toAlgHom.toRingHom : E →+* E) with commutes' := fun t => symm_apply_toE_eq K σ R t }

theorem isIntegral_toE_symm_apply (σ : E ≃ₐ[K] E) (R : Subalgebra k K) {x : E} (hx : IsIntegral (Statement.mapToExtension K R) x) :
    IsIntegral (Statement.mapToExtension K R) (σ.symm x) :=
  hx.map (autSymmOverPoint K σ R)

theorem isIntegral_toE_apply (σ : E ≃ₐ[K] E) (R : Subalgebra k K) {x : E} (hx : IsIntegral (Statement.mapToExtension K R) x) :
    IsIntegral (Statement.mapToExtension K R) (σ x) := by
  have := isIntegral_toE_symm_apply K σ.symm R hx
  simpa using this

theorem integralClosureIn_adjoin_autImage (σ : E ≃ₐ[K] E) (R : Subalgebra k K) (D : Subalgebra k E) :
    integralClosureIn K R (IntermediateField.adjoin k ((autImage K σ D : Subalgebra k E) : Set E)) =
      autImage K σ (integralClosureIn K R (IntermediateField.adjoin k (D : Set E))) := by
  ext x
  rw [mem_autImage_iff_symm_mem]
  unfold integralClosureIn
  simp only [Algebra.mem_inf, Subalgebra.mem_restrictScalars, mem_integralClosure_iff,
    IntermediateField.mem_toSubalgebra]
  rw [mem_adjoin_autImage_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨isIntegral_toE_symm_apply K σ R h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := isIntegral_toE_apply K σ R h1
    simpa using this

theorem dominates_toE_of_autImage (σ : E ≃ₐ[K] E) (R : Subalgebra k K) {O : Subalgebra k E}
    (h : Dominates (autImage K σ O) (Statement.mapToExtension K R)) : Dominates O (Statement.mapToExtension K R) := by
  have hfix : ∀ t ∈ Statement.mapToExtension K R, σ.symm t = t := fun t ht => symm_apply_toE_eq K σ R ⟨t, ht⟩
  have hfix' : ∀ t ∈ Statement.mapToExtension K R, σ t = t := fun t ht => aut_apply_of_mem_toE K σ R ht
  have hsub : ∀ t ∈ Statement.mapToExtension K R, t ∈ O := by
    intro t ht
    have := (mem_autImage_iff_symm_mem K σ O t).1 (h.1 ht)
    rwa [hfix t ht] at this
  refine ⟨fun t ht => hsub t ht, fun f hf => ⟨hsub f hf.1, fun hU => ?_⟩⟩
  apply (h.2 hf).2
  obtain ⟨h1, h2, h3⟩ := hU
  refine ⟨⟨f, h1, hfix' f hf.1⟩, h2, ⟨f⁻¹, h3, ?_⟩⟩
  rw [map_inv₀]
  show (σ f)⁻¹ = f⁻¹
  rw [hfix' f hf.1]

end Transport

variable (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)

def SystemChartLocalIsNormalizationLocal : Prop :=
  IsNormalVariety X → ∀ (Y : Model k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) →
  ∀ (CS : ChartFamily k E), ChartsQuasiFiniteSeparated K Y CS → (∀ c, ∀ a : K, (a : E) ∈ fracE (CS.chart c)) →
  ∀ B : Subalgebra k E, IsEtaleChart K CS B → IsSystemChart K CS B →
  ∀ P : Ideal B, P.IsPrime → ∀ R ∈ Y, LiesOverPoint K B P R →
    ∃ M : Ideal (integralClosureIn K R (IntermediateField.adjoin k (B : Set E))), M.IsMaximal ∧
      locE B P = locE (integralClosureIn K R (IntermediateField.adjoin k (B : Set E))) M

theorem systemChartLocalIsNormalizationLocal : SystemChartLocalIsNormalizationLocal K X π := by
  intro _ Y _ CS hzs _ B _ hSys P hP R hR hlo
  obtain ⟨c, σ, g, hg, hg0, rfl⟩ := hSys
  have hle : CS.chart c ≤ awayE (CS.chart c) g := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  set P₀ := P.comap (autImageHom K σ (awayE (CS.chart c) g)) with hP₀
  have hP₀p : P₀.IsPrime := Ideal.IsPrime.comap _
  set Pc := P₀.comap (Subalgebra.inclusion hle) with hPc
  have hPcp : Pc.IsPrime := Ideal.IsPrime.comap _
  have hO : locE (autImage K σ (awayE (CS.chart c) g)) P = autImage K σ (locE (CS.chart c) Pc) := by
    conv_lhs => rw [eq_autImageIdeal_comap_autImageHom K σ P]
    rw [locE_autImage_eq_autImage_locE K σ hP₀p, locE_awayE_eq_locE_comap hg hg0 hle hP₀p]
  have hloc : LiesOverPoint K (CS.chart c) Pc R := by
    unfold LiesOverPoint
    unfold LiesOverPoint at hlo
    rw [hO] at hlo
    exact dominates_toE_of_autImage K σ R hlo
  obtain ⟨Mc, hMc, hzc⟩ := hzs.1 c Pc hPcp R hR hloc
  rw [integralClosureIn_adjoin_autImage K σ R, adjoin_awayE_eq_adjoin hg]
  refine ⟨autImageIdeal K σ Mc, autImageIdeal_isMaximal K σ hMc, ?_⟩
  rw [hO, locE_autImage_eq_autImage_locE K σ hMc.isPrime, hzc]

end Foliation.AllRanks.Global.FieldCriterion

end
