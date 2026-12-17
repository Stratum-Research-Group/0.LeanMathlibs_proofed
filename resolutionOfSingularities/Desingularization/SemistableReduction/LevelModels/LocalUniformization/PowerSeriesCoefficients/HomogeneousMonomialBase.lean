import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra MvPowerSeries
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_isHomogeneous_isUnitIn_div_of_mem_monomials (hB : SpecLocalizationProperties vk) (hT : TorusPresentationProperties vk) (hK : CoeffPreservationProperties vk)
    {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j) (π : IdealSheaf vk K)
    (A R : Subalgebra vk.integer K) (S : Set K) (hA : GlobalPrincipalization.IsAffineChart A) (hGA : G.IsHomogeneousSubalgebra A) (hR : R ∈ spec A)
    (hSA : S ⊆ A) (hShom : ∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f) (hS0 : ∃ f ∈ S, f ≠ 0) (hπ : π R = span R S)
    {m : K} (hm : m ∈ monomials π R) : ∃ t, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G t ∧ t ≠ 0 ∧ IsUnitIn R (m / t) := by
  have hEF : Algebra.EssFiniteType k K := by
    obtain ⟨⟨t, ht⟩, hfrac, -⟩ := hA
    have hsub : ∀ z ∈ A, z ∈ Algebra.adjoin k (t : Set K) := fun z hz => by
      rw [← ht] at hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin hx
      | algebraMap c => exact Subalgebra.algebraMap_mem _ (c : k)
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    rw [Algebra.essFiniteType_iff]
    refine ⟨t, fun x => ?_⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    refine ⟨b, hsub b hb, isUnit_iff_ne_zero.2 hb0, ?_⟩
    rw [div_mul_cancel₀ a hb0]
    exact hsub a ha
  obtain ⟨p, hp⟩ := hT.ex G hEF
  have hmove : IsDeformationMap (p.τ : K → MvPowerSeries (Fin p.N) K) := p.id0
  obtain ⟨hlocR, hloc⟩ := hB.spec_iff.1 hR
  have hAR : A ≤ R := hloc.1
  have hkR : MapsCoeffsInto p.τ R := hT.keeps hp hGA hloc
  have hlocA : IsLocalizationOf A A := ⟨le_rfl, fun x hx => ⟨x, hx, 1, A.one_mem, isUnitIn_one A, by simp⟩⟩
  have hkA : MapsCoeffsInto p.τ A := hT.keeps hp hGA hlocA
  have hpt : IsPoint R := ⟨A, hA, hR⟩
  have hSR : S ⊆ R := fun x hx => hAR (hSA hx)
  have hcS : ∀ f ∈ S, HasCoeffsIn (span R S) (p.τ f) := by
    intro f hf d
    obtain ⟨u, hu, -, hτ⟩ := hT.scales hp f (hShom f hf)
    rw [hτ, MvPowerSeries.coeff_C_mul, mul_comm]
    exact mul_mem_span ((bot_le : (⊥ : Subalgebra vk.integer K) ≤ R) (hu d)) (subset_span R S hf)
  have hsc : ScalesByUnit R p.τ m := by
    obtain ⟨f, hfS, hf0⟩ := hS0
    have hfπ : f ∈ π R := by rw [hπ]; exact subset_span R S hfS
    exact ScalesByUnit.scalesByUnit_of_mem_radical hK p.τ hmove p.lev hpt hkR hm.1 hf0
      (ScalesByUnit.scalesByUnit_mono (fun x hx => (bot_le : (⊥ : Subalgebra vk.integer K) ≤ R) hx)
        (hT.scales hp f (hShom f hfS))) (hm.2.2 hfπ)
  obtain ⟨u, hu, -, hτm⟩ := hsc
  set I : Set K := {x | x ∈ A ∧ x ∈ span R {m}} with hIdef
  have hIA : I ⊆ A := fun x hx => hx.1
  have hIspan : span A I = I := by
    refine Set.Subset.antisymm ?_ (subset_span A I)
    intro x hx
    change x ∈ Submodule.span A I at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨A.zero_mem, (Submodule.span R {m}).zero_mem⟩
    | add y z _ _ hy hz => exact ⟨A.add_mem hy.1 hz.1, (Submodule.span R {m}).add_mem hy.2 hz.2⟩
    | smul r y _ hy =>
      rw [Subalgebra.smul_def]; exact ⟨A.mul_mem r.2 hy.1, mul_mem_span (hAR r.2) hy.2⟩
  have hcm : ∀ f ∈ ({m} : Set K), HasCoeffsIn (span R {m}) (p.τ f) := by
    intro f hf d
    rw [Set.mem_singleton_iff.1 hf, hτm, MvPowerSeries.coeff_C_mul, mul_comm]
    exact mul_mem_span (hu d) (subset_span R _ (Set.mem_singleton m))
  have hkI : MapsCoeffsInto p.τ I := by
    intro f hf d
    exact ⟨hkA f hf.1 d, hK.kspan p.τ hkR hcm f hf.2 d⟩
  have hIhom := hT.hom_of_keeps hp hGA hIA hIspan hkI
  have hm0 : m ≠ 0 := hm.2.1
  have hmI : m ∈ span R I := by
    obtain ⟨a, ha, b, hb, hbu, hab⟩ := hloc.2 m hm.1
    have hbm : b * m = a := by rw [hab, mul_div_cancel₀ _ hbu.2.1]
    have haI : a ∈ I :=
      ⟨ha, by rw [← hbm]; exact mul_mem_span (hAR hb) (subset_span R _ (Set.mem_singleton m))⟩
    have : m = b⁻¹ * a := by rw [← hbm, inv_mul_cancel_left₀ hbu.2.1]
    rw [this]; exact mul_mem_span hbu.2.2 (subset_span R I haI)
  have hIH : I ⊆ span R {f | f ∈ I ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f} := by
    intro x hx
    have hx' : x ∈ span A {f | f ∈ I ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f} := by rw [← hIhom]; exact hx
    exact span_mono_subalgebra hAR _ hx'
  have hspan : span R {f | f ∈ I ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f} = span R {m} := by
    apply Set.Subset.antisymm
    · exact span_subset_span_of_subset_span (fun x hx => hx.1.2)
    · apply span_subset_span_of_subset_span
      intro x hx; rw [Set.mem_singleton_iff.1 hx]
      exact span_subset_span_of_subset_span hIH hmI
  obtain ⟨t, htH, ht0, hst⟩ := hB.gen_of_princ hlocR hm0 hspan
  have hmt : span R {m} = span R {t} := hspan.symm.trans hst
  have hm1 : m ∈ span R {t} := by rw [← hmt]; exact subset_span R _ (Set.mem_singleton m)
  have ht1 : t ∈ span R {m} := by rw [hmt]; exact subset_span R _ (Set.mem_singleton t)
  obtain ⟨r, hr, hmr⟩ := (mem_span_singleton_iff R t m).1 hm1
  obtain ⟨s, hs, hts⟩ := (mem_span_singleton_iff R m t).1 ht1
  refine ⟨t, htH.2, ht0, ?_⟩
  have hrm : m / t = r := by rw [hmr, mul_div_cancel_right₀ _ ht0]
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_mul] at hmr; exact hm0 hmr
  have hsr : s * r = 1 := by
    apply mul_right_cancel₀ ht0
    rw [one_mul, mul_assoc, ← hmr, ← hts]
  rw [hrm]
  refine ⟨hr, hr0, ?_⟩
  rw [show r⁻¹ = s from ((mul_eq_one_iff_eq_inv₀ hr0).1 hsr).symm]; exact hs

theorem exists_isHomogeneous_monomialBase_isUnitIn_div (hB : SpecLocalizationProperties vk) (hT : TorusPresentationProperties vk) (hK : CoeffPreservationProperties vk) (hTermMemMonomialsAndNonUnitIff : LogCharts.TermMemMonomialsAndNonUnitIff vk)
    {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j) (π : IdealSheaf vk K)
    (A R : Subalgebra vk.integer K) (S : Set K) (hA : GlobalPrincipalization.IsAffineChart A) (hGA : G.IsHomogeneousSubalgebra A) (hR : R ∈ spec A)
    (hSA : S ⊆ A) (hShom : ∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f) (hS0 : ∃ f ∈ S, f ≠ 0) (hπ : π R = span R S)
    (c : LogCoordinates R (π R)) :
    ∃ e' : Fin c.r → Kˣ, (∀ i, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G (e' i : K)) ∧ ∀ a, IsUnitIn R (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial c.e a / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' a) := by
  have hAR : A ≤ R := (hB.spec_iff.1 hR).2.1
  have hpt : IsPoint R := ⟨A, hA, hR⟩
  have hπR : π R ⊆ R := by rw [hπ]; exact span_subset_of_subset fun x hx => hAR (hSA hx)
  have P : ∀ a, ∃ t, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G t ∧ t ≠ 0 ∧ IsUnitIn R (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial c.e a / t) := by
    intro a
    obtain ⟨b, hb0, -, hb⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_integral_mul_mem_polytopeMonoid (vk := vk) c.t ((1 : k), a)
    have hb' : b * 1 ≠ 0 := by rw [mul_one]; exact hb0
    obtain ⟨t, ⟨l, hl⟩, ht0, htu⟩ := exists_isHomogeneous_isUnitIn_div_of_mem_monomials hB hT hK G π A R S hA hGA hR hSA hShom hS0 hπ
      ((hTermMemMonomialsAndNonUnitIff K π R hpt hπR c (b * 1, a) hb hb').1)
    refine ⟨b⁻¹ • t, ⟨l, (G.pc l).smul_mem _ hl⟩, smul_ne_zero (inv_ne_zero hb0) ht0, ?_⟩
    have hbK : algebraMap k K b ≠ 0 := (map_ne_zero _).2 hb0
    have he : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial c.e a / (b⁻¹ • t) = monomialTerm c.e (b * 1, a) / t := by
      rw [Algebra.smul_def, map_inv₀, mul_one]
      change Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial c.e a / ((algebraMap k K b)⁻¹ * t) =
        algebraMap k K b * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial c.e a / t
      field_simp
    rw [he]; exact htu
  choose t ht hne hu using fun i : Fin c.r => P (Pi.single i 1)
  refine ⟨fun i => Units.mk0 (t i) (hne i), fun i => ht i, fun a => ?_⟩
  rw [laurentMonomial_div]
  refine isUnitIn_prod _ _ fun i _ => isUnitIn_zpow ?_ _
  have := hu i; rw [laurentMonomial_single] at this; exact this

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord
