import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination

universe u

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.mem_residueImage {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {R : Subalgebra k K} {x : K'} :
    x ∈ Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R ↔ ∃ f : ξ, (f : K) ∈ R ∧ ρ f = x := by
  show x ∈ Subalgebra.map ρ (Subalgebra.comap ξ.val R) ↔ _
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.apply_mem_residueImage {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K']
    [Algebra k K'] {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {R : Subalgebra k K} (f : ξ) (hf : (f : K) ∈ R) :
    ρ f ∈ Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R := by
  exact mem_residueImage.2 ⟨f, hf, rfl⟩

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.residueImage_mono {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {R S : Subalgebra k K} (h : R ≤ S) :
    Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R ≤ Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ S := by
  intro x hx
  obtain ⟨f, hf, e⟩ := mem_residueImage.1 hx
  exact mem_residueImage.2 ⟨f, h hf, e⟩

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.apply_ne_zero_iff_isUnitIn {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K']
    [Algebra k K'] {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) (f : ξ) :
    ρ f ≠ 0 ↔ Desingularization.LogRegularModels.IsUnitIn ξ (f : K) := by
  rw [Ne, hρ.2 f, not_not]

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.isUnitIn_of_le {k K : Type u} [Field k] [Field K] [Algebra k K] {ξ R : Subalgebra k K}
    (h : R ≤ ξ) {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn ξ x := by
  exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono h hx

noncomputable def Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.unitInv {k K : Type u} [Field k] [Field K] [Algebra k K] {ξ : Subalgebra k K}
    (f : ξ) (h : Desingularization.LogRegularModels.IsUnitIn ξ (f : K)) : ξ :=
  ⟨(f : K)⁻¹, h.2.2⟩

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.mul_unitInv {k K : Type u} [Field k] [Field K] [Algebra k K] {ξ : Subalgebra k K}
    (f : ξ) (h : Desingularization.LogRegularModels.IsUnitIn ξ (f : K)) : f * Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.unitInv f h = 1 := by
  apply Subtype.ext
  show (f : K) * (f : K)⁻¹ = 1
  exact mul_inv_cancel₀ h.2.1

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.apply_unitInv {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K']
    [Algebra k K'] {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (f : ξ) (h : Desingularization.LogRegularModels.IsUnitIn ξ (f : K)) :
    ρ (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.unitInv f h) = (ρ f)⁻¹ := by
  have e := congrArg ρ (mul_unitInv f h)
  rw [map_mul, map_one] at e
  exact eq_inv_of_mul_eq_one_right e

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.isUnitIn_residueImage {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) {R : Subalgebra k K} (hRξ : R ≤ ξ)
    (f : ξ) (hf : Desingularization.LogRegularModels.IsUnitIn R (f : K)) : Desingularization.LogRegularModels.IsUnitIn (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) (ρ f) := by
  have hξ : Desingularization.LogRegularModels.IsUnitIn ξ (f : K) := isUnitIn_of_le hRξ hf
  refine ⟨apply_mem_residueImage f hf.1, (apply_ne_zero_iff_isUnitIn hρ f).2 hξ, ?_⟩
  rw [← apply_unitInv f hξ]
  exact apply_mem_residueImage _ hf.2.2

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.isLocalSubalgebra_residueImage {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K']
    [Algebra k K'] {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) {R : Subalgebra k K}
    (hRξ : R ≤ ξ) (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_residueImage.1 hx
  rcases hR _ hf with h1 | h1
  · exact Or.inl (isUnitIn_residueImage hρ hRξ f h1)
  · have e : ρ (1 - f) = 1 - ρ f := by rw [map_sub, map_one]
    have h2 : Desingularization.LogRegularModels.IsUnitIn R (((1 - f : ξ)) : K) := by simpa using h1
    have h3 := isUnitIn_residueImage hρ hRξ (1 - f) h2
    rw [e] at h3
    exact Or.inr h3

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.mem_nonUnits_residueImage {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) {R : Subalgebra k K} (hRξ : R ≤ ξ)
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (f : ξ) (hf : (f : K) ∈ Desingularization.LogRegularModels.nonUnits R) :
    ρ f ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) := by
  refine ⟨apply_mem_residueImage f hf.1, fun hu => hf.2 ?_⟩
  obtain ⟨g, hg, hge⟩ := mem_residueImage.1 hu.2.2
  have hfg : ρ (f * g) = 1 := by
    rw [map_mul, hge]
    exact mul_inv_cancel₀ hu.2.1
  have hz : ρ (1 - f * g) = 0 := by rw [map_sub, map_one, hfg, sub_self]
  have hn : ¬ Desingularization.LogRegularModels.IsUnitIn ξ (((1 - f * g : ξ)) : K) := (hρ.2 _).1 hz
  have hmem : (f : K) * (g : K) ∈ R := R.mul_mem hf.1 hg
  rcases hR _ hmem with h1 | h1
  · exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.of_mul_left h1 hf.1 hg
  · exact absurd (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hRξ (by simpa using h1)) hn

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.exists_mem_nonUnits_of_mem_nonUnits_residueImage {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) {R : Subalgebra k K} (hRξ : R ≤ ξ)
    {x : K'} (hx : x ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R)) :
    ∃ f : ξ, (f : K) ∈ Desingularization.LogRegularModels.nonUnits R ∧ ρ f = x := by
  obtain ⟨f, hf, rfl⟩ := mem_residueImage.1 hx.1
  exact ⟨f, ⟨hf, fun hu => hx.2 (isUnitIn_residueImage hρ hRξ f hu)⟩, rfl⟩

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.isLocalizationOf_residueImage {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K']
    [Algebra k K'] {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) {A R : Subalgebra k K}
    (hRξ : R ≤ ξ) (h : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf A R) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ A) (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) := by
  refine ⟨residueImage_mono h.1, ?_⟩
  intro y hy
  obtain ⟨f, hf, rfl⟩ := mem_residueImage.1 hy
  obtain ⟨a, ha, b, hb, hbu, hab⟩ := h.2 _ hf
  have haξ : a ∈ ξ := hRξ (h.1 ha)
  have hbξ : b ∈ ξ := hRξ (h.1 hb)
  have hbu' := isUnitIn_residueImage hρ hRξ ⟨b, hbξ⟩ hbu
  refine ⟨ρ ⟨a, haξ⟩, apply_mem_residueImage _ ha, ρ ⟨b, hbξ⟩, apply_mem_residueImage _ hb, hbu', ?_⟩
  have e : f * ⟨b, hbξ⟩ = ⟨a, haξ⟩ := by
    apply Subtype.ext
    show (f : K) * b = a
    rw [hab, div_mul_cancel₀ _ hbu.2.1]
  rw [eq_div_iff hbu'.2.1, ← map_mul, e]

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.residueImage_mem_spec {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) {A R : Subalgebra k K} (hRξ : R ≤ ξ)
    (h : R ∈ Desingularization.LogRegularModels.spec A) : Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ A) := by
  obtain ⟨p, hp, rfl⟩ := h
  have hL : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ (Desingularization.LogRegularModels.localizationAt A p)) :=
    isLocalSubalgebra_residueImage hρ hRξ (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp)
  have hO := isLocalizationOf_residueImage hρ hRξ (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationOf_localizationAt hp)
  exact ⟨Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal hO.1 hL, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isPrime_comapMaximalIdeal hO.1 hL, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.eq_localizationAt_comapMaximalIdeal hL hO⟩

noncomputable def Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.comapSubalgebra {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K']
    [Algebra k K'] {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (R' : Subalgebra k K') : Subalgebra k K :=
  Subalgebra.map ξ.val (Subalgebra.comap ρ R')

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.mem_comapSubalgebra {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {R' : Subalgebra k K'} {x : K} :
    x ∈ Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.comapSubalgebra ρ R' ↔ ∃ h : x ∈ ξ, ρ ⟨x, h⟩ ∈ R' := by
  show x ∈ Subalgebra.map ξ.val (Subalgebra.comap ρ R') ↔ _
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.comapSubalgebra_le {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (R' : Subalgebra k K') : Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.comapSubalgebra ρ R' ≤ ξ := by
  intro x hx
  exact (mem_comapSubalgebra.1 hx).1

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.isUnitIn_comapSubalgebra {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) {R' : Subalgebra k K'} (f : ξ)
    (hf : Desingularization.LogRegularModels.IsUnitIn R' (ρ f)) : Desingularization.LogRegularModels.IsUnitIn (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.comapSubalgebra ρ R') (f : K) := by
  have hξ : Desingularization.LogRegularModels.IsUnitIn ξ (f : K) := (apply_ne_zero_iff_isUnitIn hρ f).1 hf.2.1
  refine ⟨mem_comapSubalgebra.2 ⟨f.2, hf.1⟩, hξ.2.1, mem_comapSubalgebra.2 ⟨hξ.2.2, ?_⟩⟩
  change ρ (unitInv f hξ) ∈ R'
  rw [apply_unitInv f hξ]
  exact hf.2.2

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.isUnitIn_of_isUnitIn_comapSubalgebra {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K']
    [Algebra k K'] {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) {R' : Subalgebra k K'}
    (f : ξ) (hf : Desingularization.LogRegularModels.IsUnitIn (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.comapSubalgebra ρ R') (f : K)) : Desingularization.LogRegularModels.IsUnitIn R' (ρ f) := by
  obtain ⟨h1, h1'⟩ := mem_comapSubalgebra.1 hf.1
  obtain ⟨h2, h2'⟩ := mem_comapSubalgebra.1 hf.2.2
  have hξ : Desingularization.LogRegularModels.IsUnitIn ξ (f : K) := ⟨f.2, hf.2.1, h2⟩
  refine ⟨h1', (apply_ne_zero_iff_isUnitIn hρ f).2 hξ, ?_⟩
  rw [← apply_unitInv f hξ]
  exact h2'

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.isLocalSubalgebra_comapSubalgebra {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K']
    [Algebra k K'] {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) {R' : Subalgebra k K'}
    (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.comapSubalgebra ρ R') := by
  intro x hx
  obtain ⟨h, hx'⟩ := mem_comapSubalgebra.1 hx
  rcases hR' _ hx' with h1 | h1
  · exact Or.inl (isUnitIn_comapSubalgebra hρ ⟨x, h⟩ h1)
  · have e : ρ (1 - ⟨x, h⟩) = 1 - ρ ⟨x, h⟩ := by rw [map_sub, map_one]
    have h3 := isUnitIn_comapSubalgebra hρ (1 - ⟨x, h⟩) (by rw [e]; exact h1)
    exact Or.inr (by simpa using h3)

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.dominates_comapSubalgebra {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) {R : Subalgebra k K}
    {R' : Subalgebra k K'} (hRξ : R ≤ ξ) (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    (hd : Desingularization.LogRegularModels.Dominates R' (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R)) : Desingularization.LogRegularModels.Dominates (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.comapSubalgebra ρ R') R := by
  have hle : R ≤ comapSubalgebra ρ R' := fun x hx => mem_comapSubalgebra.2 ⟨hRξ hx, hd.1 (apply_mem_residueImage ⟨x, hRξ hx⟩ hx)⟩
  refine ⟨hle, fun x hx => ⟨hle hx.1, fun hu => ?_⟩⟩
  have h1 := mem_nonUnits_residueImage hρ hRξ hR ⟨x, hRξ hx.1⟩ hx
  exact (hd.2 h1).2 (isUnitIn_of_isUnitIn_comapSubalgebra hρ ⟨x, hRξ hx.1⟩ hu)

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.isLocalSubalgebra_of_mem {k K : Type u} [Field k] [Field K] [Algebra k K] (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k)
    {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, ⟨p, hp, rfl⟩, -⟩ := hV.pt hX hR
  exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp

theorem Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.eq_of_liesOverPoint {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K']
    [Algebra k K'] {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ)
    {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R' : Subalgebra k K'} {R₁ R₂ : Subalgebra k K}
    (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (h1 : Desingularization.SemistableReduction.SingularLocusIdeals.LiesOverPoint X ρ R' R₁) (h2 : Desingularization.SemistableReduction.SingularLocusIdeals.LiesOverPoint X ρ R' R₂) : R₁ = R₂ := by
  obtain ⟨m1, l1, d1⟩ := h1
  obtain ⟨m2, l2, d2⟩ := h2
  exact hV.dom_eq hX m1 m2 (isLocalSubalgebra_comapSubalgebra hρ hR') (dominates_comapSubalgebra hρ l1 (isLocalSubalgebra_of_mem hV hX m1) d1)
    (dominates_comapSubalgebra hρ l2 (isLocalSubalgebra_of_mem hV hX m2) d2)
