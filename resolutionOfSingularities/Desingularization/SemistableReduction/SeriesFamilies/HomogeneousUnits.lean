import Desingularization.SemistableReduction.SeriesFamilies.LaurentMonomialSpan
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra MvPowerSeries
universe u
variable {k : Type u} [Field k]

theorem exists_homogeneous_isUnitIn_div_of_mem_monomials (hB : SubalgebraSpectrumProperties k) (hT : HasTorusPresentations k) (hK : CoeffPreservationProperties k)
    {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (π : Desingularization.LogRegularModels.IdealSheaf k K)
    (A R : Subalgebra k K) (S : Set K) (hA : Desingularization.LogRegularModels.IsAffineChart A) (hGA : G.IsInvariant A) (hR : R ∈ Desingularization.LogRegularModels.spec A)
    (hSA : S ⊆ A) (hShom : ∀ f ∈ S, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f) (hS0 : ∃ f ∈ S, f ≠ 0) (hπ : π R = Desingularization.LogRegularModels.spanIn R S)
    {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R) : ∃ t, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G t ∧ t ≠ 0 ∧ Desingularization.LogRegularModels.IsUnitIn R (m / t) := by
  obtain ⟨p, hp⟩ := hT.ex G
  have hmove : IsDeformation (p.τ : K → MvPowerSeries (Fin p.N) K) := p.id0
  obtain ⟨hlocR, hloc⟩ := hB.spec_iff.1 hR
  have hAR : A ≤ R := hloc.1
  have hkR : PreservesCoeffs p.τ R := hT.keeps hp hGA hloc
  have hlocA : IsLocalizationOf A A := ⟨le_rfl, fun x hx => ⟨x, hx, 1, A.one_mem, isUnitIn_one A, by simp⟩⟩
  have hkA : PreservesCoeffs p.τ A := hT.keeps hp hGA hlocA
  have hpt : IsPoint R := ⟨A, hA, hR⟩
  have hSR : S ⊆ R := fun x hx => hAR (hSA hx)
  have hπR : π R ⊆ R := by rw [hπ]; exact spanIn_subset_of_subset hSR
  have hπ0 : ∃ f ∈ π R, f ≠ 0 := by
    obtain ⟨f, hf, hf0⟩ := hS0; exact ⟨f, by rw [hπ]; exact subset_spanIn R S hf, hf0⟩
  have hcS : ∀ f ∈ S, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R S) (p.τ f) := by
    intro f hf d
    obtain ⟨u, hu, -, hτ⟩ := hT.scales hp f (hShom f hf)
    rw [hτ, MvPowerSeries.coeff_C_mul, mul_comm]
    exact mul_mem_spanIn ((bot_le : (⊥ : Subalgebra k K) ≤ R) (hu d)) (subset_spanIn R S hf)
  have hcπ : ∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) (p.τ f) := by
    intro f hf d
    rw [hπ] at hf ⊢
    have h := hK.kspan p.τ hkR hcS f hf d
    exact ⟨spanIn_subset_of_subset hSR h, 1, by rw [pow_one]; exact subset_spanIn R _ h⟩
  have hsc : MapsToUnitMultiple R p.τ m := hK.kmono p.τ hmove hpt hkR hπR hπ0 hcπ hm.1 hm.2.1 hm.2.2
  obtain ⟨u, hu, -, hτm⟩ := hsc
  set I : Set K := {x | x ∈ A ∧ x ∈ Desingularization.LogRegularModels.spanIn R {m}} with hIdef
  have hIA : I ⊆ A := fun x hx => hx.1
  have hIspan : Desingularization.LogRegularModels.spanIn A I = I := by
    refine Set.Subset.antisymm ?_ (subset_spanIn A I)
    intro x hx
    change x ∈ Submodule.span A I at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨A.zero_mem, (Submodule.span R {m}).zero_mem⟩
    | add y z _ _ hy hz => exact ⟨A.add_mem hy.1 hz.1, (Submodule.span R {m}).add_mem hy.2 hz.2⟩
    | smul r y _ hy => rw [Subalgebra.smul_def]; exact ⟨A.mul_mem r.2 hy.1, mul_mem_spanIn (hAR r.2) hy.2⟩
  have hcm : ∀ f ∈ ({m} : Set K), HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {m}) (p.τ f) := by
    intro f hf d
    rw [Set.mem_singleton_iff.1 hf, hτm, MvPowerSeries.coeff_C_mul, mul_comm]
    exact mul_mem_spanIn (hu d) (subset_spanIn R _ (Set.mem_singleton m))
  have hkI : PreservesCoeffs p.τ I := by
    intro f hf d
    exact ⟨hkA f hf.1 d, hK.kspan p.τ hkR hcm f hf.2 d⟩
  have hIhom := hT.hom_of_keeps hp hGA hIA hIspan hkI
  have hm0 : m ≠ 0 := hm.2.1
  have hmI : m ∈ Desingularization.LogRegularModels.spanIn R I := by
    obtain ⟨a, ha, b, hb, hbu, hab⟩ := hloc.2 m hm.1
    have hbm : b * m = a := by rw [hab, mul_div_cancel₀ _ hbu.2.1]
    have haI : a ∈ I := ⟨ha, by rw [← hbm]; exact mul_mem_spanIn (hAR hb) (subset_spanIn R _ (Set.mem_singleton m))⟩
    have : m = b⁻¹ * a := by rw [← hbm, inv_mul_cancel_left₀ hbu.2.1]
    rw [this]; exact mul_mem_spanIn hbu.2.2 (subset_spanIn R I haI)
  have hIH : I ⊆ Desingularization.LogRegularModels.spanIn R {f | f ∈ I ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f} := by
    intro x hx
    have hx' : x ∈ Desingularization.LogRegularModels.spanIn A {f | f ∈ I ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f} := by rw [← hIhom]; exact hx
    exact spanIn_mono_subalgebra hAR _ hx'
  have hspan : Desingularization.LogRegularModels.spanIn R {f | f ∈ I ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f} = Desingularization.LogRegularModels.spanIn R {m} := by
    apply Set.Subset.antisymm
    · exact spanIn_subset_spanIn_of_subset (fun x hx => hx.1.2)
    · apply spanIn_subset_spanIn_of_subset
      intro x hx; rw [Set.mem_singleton_iff.1 hx]
      exact spanIn_subset_spanIn_of_subset hIH hmI
  obtain ⟨t, htH, ht0, hst⟩ := hB.gen_of_princ hlocR hm0 hspan
  have hmt : Desingularization.LogRegularModels.spanIn R {m} = Desingularization.LogRegularModels.spanIn R {t} := hspan.symm.trans hst
  have hm1 : m ∈ Desingularization.LogRegularModels.spanIn R {t} := by rw [← hmt]; exact subset_spanIn R _ (Set.mem_singleton m)
  have ht1 : t ∈ Desingularization.LogRegularModels.spanIn R {m} := by rw [hmt]; exact subset_spanIn R _ (Set.mem_singleton t)
  obtain ⟨r, hr, hmr⟩ := (mem_spanIn_singleton R t m).1 hm1
  obtain ⟨s, hs, hts⟩ := (mem_spanIn_singleton R m t).1 ht1
  refine ⟨t, htH.2, ht0, ?_⟩
  have hrm : m / t = r := by rw [hmr, mul_div_cancel_right₀ _ ht0]
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_mul] at hmr; exact hm0 hmr
  have hsr : s * r = 1 := by
    apply mul_right_cancel₀ ht0
    rw [one_mul, mul_assoc, ← hmr, ← hts]
  rw [hrm]
  refine ⟨hr, hr0, ?_⟩
  rw [show r⁻¹ = s from ((mul_eq_one_iff_eq_inv₀ hr0).1 hsr).symm]; exact hs

theorem exists_homogeneous_units_laurentMonomial_div_isUnitIn (hB : SubalgebraSpectrumProperties k) (hT : HasTorusPresentations k) (hK : CoeffPreservationProperties k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k)
    {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (π : Desingularization.LogRegularModels.IdealSheaf k K)
    (A R : Subalgebra k K) (S : Set K) (hA : Desingularization.LogRegularModels.IsAffineChart A) (hGA : G.IsInvariant A) (hR : R ∈ Desingularization.LogRegularModels.spec A)
    (hSA : S ⊆ A) (hShom : ∀ f ∈ S, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f) (hS0 : ∃ f ∈ S, f ≠ 0) (hπ : π R = Desingularization.LogRegularModels.spanIn R S)
    (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) :
    ∃ e' : Fin c.r → Kˣ, (∀ i, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (e' i : K)) ∧ ∀ a, Desingularization.LogRegularModels.IsUnitIn R (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial c.e a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' a) := by
  have hAR : A ≤ R := (hB.spec_iff.1 hR).2.1
  have hpt : IsPoint R := ⟨A, hA, hR⟩
  have hπR : π R ⊆ R := by rw [hπ]; exact spanIn_subset_of_subset fun x hx => hAR (hSA hx)
  have P : ∀ a, ∃ t, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G t ∧ t ≠ 0 ∧ Desingularization.LogRegularModels.IsUnitIn R (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial c.e a / t) := by
    intro a
    have ha : a ∈ AddSubgroup.closure (c.Q : Set (Fin c.r → ℤ)) := by rw [c.gen]; trivial
    induction ha using AddSubgroup.closure_induction with
    | mem x hx => exact exists_homogeneous_isUnitIn_div_of_mem_monomials hB hT hK G π A R S hA hGA hR hSA hShom hS0 hπ ((hMonoidMonomialsAreMonomial K π R hpt hπR c x hx).1)
    | zero => exact ⟨1, ⟨0, G.one⟩, one_ne_zero, by rw [laurentMonomial_zero, div_one]; exact isUnitIn_one R⟩
    | add x y _ _ hx hy =>
      obtain ⟨t, ⟨l, hl⟩, ht0, htu⟩ := hx
      obtain ⟨t', ⟨l', hl'⟩, ht0', htu'⟩ := hy
      refine ⟨t * t', ⟨l + l', G.mul l l' t t' hl hl'⟩, mul_ne_zero ht0 ht0', ?_⟩
      rw [laurentMonomial_add, mul_div_mul_comm]; exact isUnitIn_mul htu htu'
    | neg x _ hx =>
      obtain ⟨t, ⟨l, hl⟩, ht0, htu⟩ := hx
      refine ⟨t⁻¹, ⟨-l, G.inv l t hl⟩, inv_ne_zero ht0, ?_⟩
      rw [laurentMonomial_neg, inv_div_inv, ← inv_div]; exact isUnitIn_inv htu
  choose t ht hne hu using fun i : Fin c.r => P (Pi.single i 1)
  refine ⟨fun i => Units.mk0 (t i) (hne i), fun i => ht i, fun a => ?_⟩
  rw [laurentMonomial_div_laurentMonomial]
  refine isUnitIn_prod _ _ fun i _ => isUnitIn_zpow ?_ _
  have := hu i; rw [laurentMonomial_single] at this; exact this

end Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord
