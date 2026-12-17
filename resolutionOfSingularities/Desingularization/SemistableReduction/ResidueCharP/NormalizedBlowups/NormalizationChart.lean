import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SectionToField
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ChartSections
open Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart Desingularization.SemistableReduction.SemistableCharts.ChartSections
open Desingularization.SemistableReduction.LevelSubrings.NormalizedClosureChart (sectionToField)

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions

theorem isIntegral_of_le {A B : Subalgebra vk.integer K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) : IsIntegral B x := by
  let _ : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ normalization A := fun y hy =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := (⟨y, hy⟩ : A)))

theorem normalization_mono {A B : Subalgebra vk.integer K} (h : A ≤ B) : normalization A ≤ normalization B := fun _ hx =>
  mem_normalization_iff.2 (isIntegral_of_le h (mem_normalization_iff.1 hx))

theorem isIntegral_of_isIntegral_normalization {A : Subalgebra vk.integer K} {x : K} (hx : IsIntegral (normalization A) x) : IsIntegral A x := by
  let _ : Algebra A (normalization A) := (Subalgebra.inclusion (le_normalization A)).toRingHom.toAlgebra
  have : IsScalarTower A (normalization A) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral A (normalization A) :=
    ⟨fun y => (isIntegral_algebraMap_iff (B := K)).1 (mem_normalization_iff.1 y.2)⟩
  exact isIntegral_trans x hx

theorem exists_mul_isIntegral_of_isIntegral_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) {x : K} (hx : IsIntegral (localizationAt A p) x) :
    ∃ m : A, m ∉ p ∧ IsIntegral A ((m : K) * x) := by
  let _ : Algebra A (localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  have : IsScalarTower A (localizationAt A p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization p.primeCompl (localizationAt A p) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · have u := isUnitIn_localizationAt y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  exact ⟨m, m.2, hm⟩

theorem exists_isUnitIn_mul_isIntegral_of_mem_spec {A R : Subalgebra vk.integer K} (hR : R ∈ spec A) {x : K} (hx : IsIntegral R x) :
    ∃ m ∈ A, IsUnitIn R m ∧ IsIntegral A (m * x) := by
  obtain ⟨p, hp, rfl⟩ := hR
  obtain ⟨m, hm, h⟩ := exists_mul_isIntegral_of_isIntegral_localizationAt hp hx
  exact ⟨m, m.2, isUnitIn_localizationAt hm, h⟩

theorem mem_of_isIntegral_of_mem_spec_normalization {A R : Subalgebra vk.integer K} (hR : R ∈ spec (normalization A)) {x : K} (hx : IsIntegral R x) :
    x ∈ R := by
  obtain ⟨m, -, hu, h⟩ := exists_isUnitIn_mul_isIntegral_of_mem_spec hR hx
  have hm : m * x ∈ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR (mem_normalization_iff.2 (isIntegral_of_isIntegral_normalization h))
  rw [← inv_mul_cancel_left₀ hu.2.1 x]
  exact mul_mem hu.2.2 hm

theorem exists_pow_mul_isIntegral_of_isIntegral_away {C D : Subalgebra vk.integer K} (hCD : C ≤ D) {t : K} (ht : t ∈ C) (ht0 : t ≠ 0) (hti : t⁻¹ ∈ D)
    (hD : ∀ x ∈ D, ∃ n : ℕ, x * t ^ n ∈ C) {x : K} (hx : IsIntegral D x) : ∃ n : ℕ, IsIntegral C (t ^ n * x) := by
  let _ : Algebra C D := (Subalgebra.inclusion hCD).toRingHom.toAlgebra
  have : IsScalarTower C D K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization (Submonoid.powers (⟨t, ht⟩ : C)) D := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · obtain ⟨_, n, rfl⟩ := y
      refine IsUnit.of_mul_eq_one ⟨(t⁻¹) ^ n, pow_mem hti n⟩ (Subtype.ext ?_)
      show t ^ n * (t⁻¹) ^ n = 1
      rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
    · obtain ⟨n, hn⟩ := hD z z.2
      exact ⟨(⟨_, hn⟩, ⟨_, n, rfl⟩), Subtype.ext rfl⟩
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨⟨_, n, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨t, ht⟩ : C)) x hx
  exact ⟨n, hm⟩

theorem mem_spec_normalization_of_mem_spec_normalization_away {C D R : Subalgebra vk.integer K} (hCD : C ≤ D) {t : K} (ht : t ∈ C) (ht0 : t ≠ 0) (hti : t⁻¹ ∈ D)
    (hD : ∀ x ∈ D, ∃ n : ℕ, x * t ^ n ∈ C) (hR : R ∈ spec (normalization D)) : R ∈ spec (normalization C) := by
  obtain ⟨hL, hle, hloc⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR
  have hDR : D ≤ R := (le_normalization D).trans hle
  have tu : IsUnitIn R t := ⟨hDR (hCD ht), ht0, hDR hti⟩
  have tun : ∀ n : ℕ, IsUnitIn R (t ^ n) := fun n => ⟨pow_mem tu.1 n, pow_ne_zero n ht0, by rw [← inv_pow]; exact pow_mem tu.2.2 n⟩
  refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.2 ⟨hL, (normalization_mono hCD).trans hle, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc x hx
  obtain ⟨n, hsa⟩ := exists_pow_mul_isIntegral_of_isIntegral_away hCD ht ht0 hti hD (mem_normalization_iff.1 ha)
  obtain ⟨m, htb⟩ := exists_pow_mul_isIntegral_of_isIntegral_away hCD ht ht0 hti hD (mem_normalization_iff.1 hb)
  have htC : ∀ n : ℕ, t ^ n ∈ normalization C := fun n => le_normalization _ (pow_mem ht n)
  refine ⟨t ^ n * a * t ^ m, mul_mem (mem_normalization_iff.2 hsa) (htC m),
    t ^ m * b * t ^ n, mul_mem (mem_normalization_iff.2 htb) (htC n), ?_, ?_⟩
  · exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul (tun m) hu) (tun n)
  · rw [show t ^ n * a * t ^ m = a * (t ^ n * t ^ m) by ring, show t ^ m * b * t ^ n = b * (t ^ n * t ^ m) by ring,
      mul_div_mul_right _ _ (mul_ne_zero (pow_ne_zero n ht0) (pow_ne_zero m ht0))]

theorem mem_spec_normalization_away_of_isUnitIn {C D R : Subalgebra vk.integer K} (hCD : C ≤ D) {t : K} (tu : IsUnitIn R t)
    (hD : ∀ x ∈ D, ∃ n : ℕ, x * t ^ n ∈ C) (hR : R ∈ spec (normalization C)) : R ∈ spec (normalization D) := by
  have hCR : C ≤ R := (le_normalization C).trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR)
  have hDR : D ≤ R := fun x hx => by
    obtain ⟨n, hn⟩ := hD x hx
    have : x = x * t ^ n * (t⁻¹) ^ n := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ tu.2.1, one_pow, mul_one]
    rw [this]
    exact mul_mem (hCR hn) (pow_mem tu.2.2 n)
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_of_le_of_le hR (normalization_mono hCD) fun x hx => mem_of_isIntegral_of_mem_spec_normalization hR (isIntegral_of_le hDR (mem_normalization_iff.1 hx))

end

section
variable {k : Type u} [Field k] (g : RankOneBase k) {G X₀ : Scheme.{u}} [IsIntegral G] (ψ : G ⟶ X₀) {K : Type u} [Field K] [Algebra g.Eb K]
  (φ : G.functionField →+* K)

theorem inv_sectionToField_mem_chart_basicOpen {U : X₀.Opens} (s : Γ(X₀, U)) (hD : ψ (genericPoint G) ∈ X₀.basicOpen s) :
    (sectionToField ψ φ U (X₀.basicOpen_le s hD) s)⁻¹ ∈ Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ _ hD := by
  have hu : IsUnit ((X₀.presheaf.map (homOfLE (X₀.basicOpen_le s)).op).hom s) := RingedSpace.isUnit_res_basicOpen _ s
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have h1 := congrArg (sectionsRingHom ψ φ _ hD) hw
  rw [map_mul, map_one, sectionsRingHom_apply, sectionsRingHom_apply, sectionToField_restrict] at h1
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact sectionToField_mem_chart g ψ φ _ hD w

theorem mem_spec_normalization_chart_of_basicOpen_eq {U U' : X₀.Opens} (hA : IsAffineOpen U) (hA' : IsAffineOpen U') (s : Γ(X₀, U)) (s' : Γ(X₀, U'))
    (he : X₀.basicOpen s = X₀.basicOpen s') (hU : ψ (genericPoint G) ∈ U) {R : Subalgebra g.vE.integer K}
    (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ U hU))) (hs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (sectionToField ψ φ U hU s)) :
    ∃ hU' : ψ (genericPoint G) ∈ U', R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ U' hU')) := by
  have hD : ψ (genericPoint G) ∈ X₀.basicOpen s := (mem_basicOpen_iff_sectionToField_ne_zero ψ φ hU s).2 hs.2.1
  have hD' : ψ (genericPoint G) ∈ X₀.basicOpen s' := he ▸ hD
  refine ⟨X₀.basicOpen_le s' hD', ?_⟩
  have h1 : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ _ hD)) :=
    mem_spec_normalization_away_of_isUnitIn (chart_le_chart_of_le g ψ φ (X₀.basicOpen_le s) hD) hs (fun x hx => exists_mul_pow_mem_chart_of_mem_chart_basicOpen g ψ φ hA s hD hx) hR
  have h2 : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ _ hD')) := by
    have key : ∀ (V : X₀.Opens) (hV : ψ (genericPoint G) ∈ V), V = X₀.basicOpen s →
        R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ V hV)) := by
      rintro V hV rfl; exact h1
    exact key _ hD' he.symm
  exact mem_spec_normalization_of_mem_spec_normalization_away (chart_le_chart_of_le g ψ φ (X₀.basicOpen_le s') hD') (sectionToField_mem_chart g ψ φ U' _ s')
    ((mem_basicOpen_iff_sectionToField_ne_zero ψ φ _ s').1 hD') (inv_sectionToField_mem_chart_basicOpen g ψ φ s' hD') (fun x hx => exists_mul_pow_mem_chart_of_mem_chart_basicOpen g ψ φ hA' s' hD' hx) h2

end

end Desingularization.SemistableReduction.NormalizedBlowups.ChartSections
