import Desingularization.SemistableReduction.LogChartAlgebra.BoundaryComponentOfDvr
import Desingularization.SemistableReduction.LogChartAlgebra.StratumPointUniqueness
import Desingularization.SemistableReduction.LogChartAlgebra.UnitMonomialsAndSaturation
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
namespace BoundaryComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

section
variable {k : Type u} [Field k]

theorem snc_of_monomialLattice_eq_top (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivisorUnit : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) (hNoFreeParametersOnStratum : LogCharts.NoFreeParametersOnStratum k) (hKr : KrullProperty k) (hUnitMonomialExpMemFaceGroup : LogCharts.UnitMonomialExponentMemUnitFaceGroup k)
    (hSI : LogCharts.SncIffMonoidFree k) {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K}
    (hGS : IsGoodModelOver X π₀ V) {R : Subalgebra k K} (hR : R ∈ V) (hLat : monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R = ⊤) :
    Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R := by
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := id hGS
  have hVo : Desingularization.LogRegularModels.IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : Desingularization.LogRegularModels.IsCoherentIdeal V (Desingularization.LogRegularModels.pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
  obtain ⟨C⟩ := hgood R hR
  obtain ⟨s, hsA, hsU, a₀, hL⟩ := hGC K (Desingularization.LogRegularModels.pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hS⟩ C
  obtain ⟨-, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRA' : R ∈ Desingularization.LogRegularModels.spec (away A s) := by rw [hspec]; exact ⟨hRA, hsU⟩
  have hPtR : IsPoint R := ⟨A, hA, hRA⟩
  have hπR : Desingularization.LogRegularModels.pullback X π₀ R ⊆ R := (hI.at_pt hVo hπ hR).1
  have hQM : ∀ b ∈ C.Q, LogCharts.laurentMonomial C.e b ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R := fun b hb =>
    (hMonoidMonomialsAreMonomial K (Desingularization.LogRegularModels.pullback X π₀) R hPtR hπR C b hb).1
  have hQR : ∀ b ∈ C.Q, LogCharts.laurentMonomial C.e b ∈ R := fun b hb => (hQM b hb).1
  have hfin : (components V (Desingularization.LogRegularModels.pullback X π₀) R).Finite :=
    (strata_finite_of_isGoodModelOver k hB hV hI hGC hCG hMonomialDivisorUnit K X π₀ V hGS).subset (fun ξ hξ => ⟨hξ.1, hξ.2.2.1⟩)
  have hinj0 : ∀ d, Desingularization.LogRegularModels.IsUnitIn R (LogCharts.laurentMonomial C.e d) → d = 0 := by
    intro d hd
    have h1 := hUnitMonomialExpMemFaceGroup K (Desingularization.LogRegularModels.pullback X π₀) (away A s) C.r C.c C.d C.e C.Q C.y C.W a₀ hL R hRA' d hd
    have hsub : {b | b ∈ C.Q ∧ Desingularization.LogRegularModels.IsUnitIn R (LogCharts.laurentMonomial C.e b)} ⊆ ({0} : Set (Fin C.r → ℤ)) := by
      rintro b ⟨hb, hU⟩
      by_contra hb0
      have h2 : LogCharts.laurentMonomial C.e b ∈ Desingularization.LogRegularModels.nonUnits R := by
        rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨b, hb, hb0, rfl⟩)
      exact h2.2 hU
    have h3 := AddSubgroup.closure_mono hsub h1
    rwa [AddSubgroup.closure_singleton_zero, AddSubgroup.mem_bot] at h3
  have hcomp : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ∃ g ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) ξ, ¬ Desingularization.LogRegularModels.IsUnitIn ξ g ∧
      (∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) ξ, ∃ n : ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n)) ∧
      ∀ a, Desingularization.LogRegularModels.IsUnitIn ξ (LogCharts.laurentMonomial C.e a / g ^ (ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e a))) := by
    intro ξ hξ
    exact exists_generator_isU_div_pow_ord hξ.2.2 C.gen (fun b hb => mem_mono_pull_of_le hB hV hI hX hπ₀ hVv hOv hR hξ.1 hξ.2.1 (hQM b hb))
  have hadd : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ∀ a b, ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e (a + b)) =
      ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e a) + ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e b) := by
    intro ξ hξ a b
    obtain ⟨g, hg, hgU, hall, hexp⟩ := hcomp ξ hξ
    apply ord_eq_of_isU_div_zpow hg hgU hall
    have e1 : LogCharts.laurentMonomial C.e (a + b) / g ^ (ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e a) + ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e b)) =
        (LogCharts.laurentMonomial C.e a / g ^ (ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e a))) *
        (LogCharts.laurentMonomial C.e b / g ^ (ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e b))) := by
      rw [laurentMonomial_add, zpow_add₀ hg.2.1]; field_simp
    rw [e1]; exact isUnit_mul (hexp a) (hexp b)
  have hmemξ : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ∀ a, (LogCharts.laurentMonomial C.e a ∈ ξ ↔ 0 ≤ ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e a)) := by
    intro ξ hξ a
    obtain ⟨g, hg, hgU, -, hexp⟩ := hcomp ξ hξ
    exact mem_iff_nonneg_of_isU_div_zpow hg.1 hg.2.1 hgU (hexp a)
  let lam : (Fin C.r → ℤ) →+ (components V (Desingularization.LogRegularModels.pullback X π₀) R → ℤ) :=
    { toFun := fun a ξ => ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 (LogCharts.laurentMonomial C.e a)
      map_zero' := by
        funext ξ; rw [laurentMonomial_zero]; exact ord_eq_zero_of_isU (isUnit_one _)
      map_add' := by intro a b; funext ξ; exact hadd ξ.1 ξ.2 a b }
  have hlam : ∀ a (ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R), lam a ξ = ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 (LogCharts.laurentMonomial C.e a) := fun _ _ => rfl
  have hmemR : ∀ a, (∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R, 0 ≤ lam a ξ) → LogCharts.laurentMonomial C.e a ∈ R := by
    intro a ha
    refine (hKr.mem hPtR).mpr fun ξ hξR hdvr => ?_
    have hξ := (hV.gen hVv hR).mp hξR
    by_cases hU : ∀ b ∈ C.Q, Desingularization.LogRegularModels.IsUnitIn ξ (LogCharts.laurentMonomial C.e b)
    · exact (isU_laurentMonomial_of_closure_eq_top C.gen hU a).1
    · push Not at hU
      obtain ⟨b, hb, hbU⟩ := hU
      have hbM := mem_mono_pull_of_le hB hV hI hX hπ₀ hVv hOv hR hξ.1 hξ.2 (hQM b hb)
      have hC : IsBoundaryComponent (Desingularization.LogRegularModels.pullback X π₀) ξ := isBoundaryComponent_of_dvr hB hV hI hMonoidMonomialsAreMonomial hNoFreeParametersOnStratum hGS hξ.1 hbM hbU
      have hξc : ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R := ⟨hξ.1, hξ.2, hC⟩
      exact (hmemξ ξ hξc a).mpr (ha ⟨ξ, hξc⟩)
  have hinj : Function.Injective lam := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have h0 : ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R, lam d ξ = 0 := fun ξ => congrFun hd ξ
    have hneg : ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R, lam (-d) ξ = 0 := fun ξ => by
      rw [map_neg, Pi.neg_apply, h0 ξ, neg_zero]
    have h1 := hmemR d (fun ξ => by rw [h0 ξ])
    have h2 := hmemR (-d) (fun ξ => by rw [hneg ξ])
    apply hinj0
    refine ⟨h1, laurentMonomial_ne_zero _ _, ?_⟩
    rw [← laurentMonomial_neg]; exact h2
  have hsurj : Function.Surjective lam := by
    intro f
    have hf : f ∈ monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R := by rw [hLat]; trivial
    have hle : monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R ≤ lam.range := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨a, -, hma⟩ := hMonomialDivisorUnit K (Desingularization.LogRegularModels.pullback X π₀) R hPtR C m hm
      refine ⟨a, funext fun ξ => ?_⟩
      obtain ⟨g, hg, hgU, hall, hexp⟩ := hcomp ξ.1 ξ.2
      show ord _ ξ.1 (LogCharts.laurentMonomial C.e a) = ord _ ξ.1 m
      symm; apply ord_eq_of_isU_div_zpow hg hgU hall
      have hg0 := hg.2.1
      have ha0 := laurentMonomial_ne_zero C.e a
      have e1 : m / g ^ ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 (LogCharts.laurentMonomial C.e a) =
          (m / LogCharts.laurentMonomial C.e a) * (LogCharts.laurentMonomial C.e a / g ^ ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 (LogCharts.laurentMonomial C.e a)) := by
        field_simp
      rw [e1]; exact isUnit_mul (isU_of_le ξ.2.2.1 hma) (hexp a)
    exact hle hf
  have hcone : ∀ a, a ∈ C.Q ↔ ∀ ξ, 0 ≤ lam a ξ := by
    intro a; constructor
    · intro ha ξ; exact (hmemξ ξ.1 ξ.2 a).mp (ξ.2.2.1 (hQR a ha))
    · intro ha
      have haR := hmemR a ha
      obtain ⟨a₀', ha₀'Q, -, hrad⟩ := C.bdry
      have hpos : ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R, 1 ≤ lam a₀' ξ := by
        intro ξ
        by_contra hlt
        have hnn : 0 ≤ lam a₀' ξ := (hmemξ ξ.1 ξ.2 a₀').mp (ξ.2.2.1 (hQR a₀' ha₀'Q))
        have h0 : lam a₀' ξ = 0 := by omega
        obtain ⟨g, hg, hgU, -, hexp⟩ := hcomp ξ.1 ξ.2
        have hU : Desingularization.LogRegularModels.IsUnitIn ξ.1 (LogCharts.laurentMonomial C.e a₀') := by
          have := hexp a₀'; rw [← hlam, h0, zpow_zero, div_one] at this; exact this
        have h1 : LogCharts.laurentMonomial C.e a₀' ∈ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback X π₀ R) := by
          rw [hrad]; exact ⟨hQR a₀' ha₀'Q, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
        obtain ⟨-, n, hn⟩ := h1
        have h2 : LogCharts.laurentMonomial C.e a₀' ^ n ∈ Desingularization.LogRegularModels.pullback X π₀ ξ.1 := by
          rw [pull_eq_spanIn_pull_of_le hB hV hI hX hπ₀ hVv hOv hR ξ.2.1 ξ.2.2.1]; exact spanIn_subset_spanIn_of_le ξ.2.2.1 _ hn
        obtain ⟨-, M, hM⟩ := hg.2.2 h2
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hM
        change (c : K) * _ = _ at hc
        apply hgU
        have h3 : Desingularization.LogRegularModels.IsUnitIn ξ.1 (g * c) := by rw [mul_comm, hc, ← pow_mul]; exact isU_pow hU _
        exact isU_left_of_isU_mul hg.1 c.2 h3
      have := hfin.fintype
      let N : ℕ := ∑ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R, (lam a ξ).toNat
      have hN : ∀ ξ, lam a ξ ≤ N := by
        intro ξ
        have h1 : (lam a ξ).toNat ≤ N :=
          Finset.single_le_sum (f := fun ξ => (lam a ξ).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ξ)
        omega
      have hNa : LogCharts.laurentMonomial C.e (N • a₀' - a) ∈ R := by
        apply hmemR
        intro ξ
        rw [map_sub, map_nsmul, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
        have := hpos ξ; have := hN ξ
        nlinarith
      have hspan : LogCharts.laurentMonomial C.e a₀' ^ N ∈ Desingularization.LogRegularModels.spanIn R {LogCharts.laurentMonomial C.e a} := by
        rw [← laurentMonomial_nsmul, show N • a₀' = a + (N • a₀' - a) by abel, laurentMonomial_add, mul_comm]
        exact mul_mem_spanIn hNa (Submodule.subset_span rfl)
      have hMa : LogCharts.laurentMonomial C.e a ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R := by
        refine ⟨haR, laurentMonomial_ne_zero _ _, fun f hf => ?_⟩
        have h1 : f ∈ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback X π₀ R) := ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
        rw [hrad] at h1
        obtain ⟨hfR, n, hn⟩ := h1
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hn
        change (c : K) * _ = _ at hc
        refine ⟨hfR, n * N, ?_⟩
        rw [pow_mul, ← hc, mul_pow]
        exact mul_mem_spanIn (R.pow_mem c.2 N) hspan
      obtain ⟨a', ha', hu⟩ := hMonomialDivisorUnit K (Desingularization.LogRegularModels.pullback X π₀) R hPtR C _ hMa
      have h5 := hinj0 (a - a') (by rw [laurentMonomial_sub]; exact hu)
      rw [sub_eq_zero] at h5; rw [h5]; exact ha'
  have : Finite (components V (Desingularization.LogRegularModels.pullback X π₀) R) := hfin.to_subtype
  obtain ⟨f, hf⟩ := exists_addEquiv_nonneg_iff_of_bijective lam ⟨hinj, hsurj⟩
  exact (hSI K (Desingularization.LogRegularModels.pullback X π₀) R hPtR C).mpr ⟨f, fun a => (hcone a).trans (hf a).symm⟩
end
end BoundaryComponents
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
