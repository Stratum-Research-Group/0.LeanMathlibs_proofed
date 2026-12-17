import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RestrictedSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RankOneValuationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HeightOneIntersection
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

namespace HeightOneLocalization
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_localizationAt_of_mul_eq {R : Subalgebra g.vE.integer K} {P : Ideal R} (a b : R) (hb : b ∉ P) (x : K) (h : x * b = a) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R P := by
  have hb0 : (b : K) ≠ 0 := fun h0 => hb (by
    rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
  have : x = a * (b : K)⁻¹ := by rw [← h, mul_inv_cancel_right₀ hb0]
  rw [this]
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2)) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem mem_localizationAt_comap_of_mem_localizationAt_localizationAt {A : Subalgebra g.vE.integer K} {p : Ideal A} (hp : p.IsPrime) (hle : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
    {P : Ideal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)} (hP : P.IsPrime) {x : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) P) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A (P.comap (Subalgebra.inclusion hle).toRingHom) := by
  obtain ⟨r, s, hs, e⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hP hx
  obtain ⟨a, b, hb, e1⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hp r.2
  obtain ⟨c, d, hd, e2⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hp s.2
  have hunit : ∀ t : A, t ∉ p → (Subalgebra.inclusion hle t) ∉ P := by
    intro t ht hmem
    have ht0 : (t : K) ≠ 0 := fun h0 => ht (by rw [show t = 0 from Subtype.ext h0]; exact p.zero_mem)
    refine hP.ne_top (Ideal.eq_top_of_isUnit_mem P hmem ((subalgebra_isUnit_iff _ _).mpr ⟨ht0, ?_⟩))
    exact Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)
  have hc : Subalgebra.inclusion hle c ∉ P := by
    intro hmem
    have : s * Subalgebra.inclusion hle d = Subalgebra.inclusion hle c := Subtype.ext e2
    rw [← this] at hmem
    exact (hP.mem_or_mem hmem).elim hs (hunit d hd)
  refine mem_localizationAt_of_mul_eq (a * d) (b * c) (fun hmem => ?_) x ?_
  · have : Subalgebra.inclusion hle b * Subalgebra.inclusion hle c ∈ P := by
      have h2 : Subalgebra.inclusion hle (b * c) ∈ P := hmem
      rwa [map_mul] at h2
    exact (hP.mem_or_mem this).elim (hunit b hb) hc
  · show x * ((b : K) * (c : K)) = (a : K) * (d : K)
    rw [← e1, ← e2, ← e]
    ring

end HeightOneLocalization

theorem principalIdealTheoremAtPoint_valuation {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.PrincipalIdealTheoremAtPoint g.vE := by
  classical
  intro K _ _ R hR f _ P hP
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  refine HeightOneLocalization.height_le_one_of_mem_minimalPrimes_span_singleton (fun a b c => ?_) f P hP
  obtain ⟨L, hch, hs⟩ := HeightOneLocalization.exists_isChartDefinedOverForm_of_finset A hA {(a : K), (b : K), (c : K)}
  have key : ∀ t : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p, (t : K) ∈ ({(a : K), (b : K), (c : K)} : Finset K) →
      t ∈ Set.range (algebraMap (HeightOneLocalization.levelBaseOfLocalization L A hA.1 hch p hp).T (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
    intro t ht
    obtain ⟨y, hy⟩ := hs t ht
    exact ⟨⟨y, by show L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p; rw [hy]; exact t.2⟩, Subtype.ext hy⟩
  exact ⟨HeightOneLocalization.levelBaseOfLocalization L A hA.1 hch p hp, key a (by simp), key b (by simp), key c (by simp)⟩

theorem localizationHeightLeOneIsRankOne_valuation {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalizationHeightLeOneIsRankOne g.vE := by
  classical
  intro K _ _ R hR P hPp hh hP0
  have hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal R := by
    obtain ⟨A, hA, p, hp, rfl⟩ := hR
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_localizationAt_of_isIntegral hp hA.2.2
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  have hle : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨y, hyP, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hval : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsValuationSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) P) := by
    intro x
    obtain ⟨L, hch, hs⟩ := HeightOneLocalization.exists_isChartDefinedOverForm_of_finset A hA {x, (y : K)}
    obtain ⟨x', hx'⟩ := hs x (by simp)
    obtain ⟨y', hy'⟩ := hs y (by simp)
    letI a4 : Algebra (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := (L.restrictSubalgebraHom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).toAlgebra
    have i1 : Module.Flat (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := HeightOneLocalization.restrictSubalgebraHom_localizationAt_flat L A hch p hp
    have i2 : IsNoetherianRing (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := HeightOneLocalization.isNoetherianRing_restrictSubalgebra_localizationAt L A hA.1 hch p hp
    have i3 : IsFractionRing (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) L.FormField := HeightOneLocalization.isFractionRing_restrictSubalgebra L A _ hA hch hle
    have i4 : IsIntegrallyClosed (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := HeightOneLocalization.isIntegrallyClosed_restrictSubalgebra L _ hN
    let S := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
    let R := L.restrictSubalgebra S
    letI : CommRing S := S.toCommRing
    letI : CommRing R := R.toCommRing
    letI : Module.Flat R S := i1
    letI : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
    have hq0 : P.under (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) ≠ ⊥ := by
      intro hb
      have hm : (⟨y', by show L.incl y' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p; rw [hy']; exact y.2⟩ : L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) ∈
          P.under (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
        show (⟨L.incl y', _⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∈ P
        convert hyP using 1
        exact Subtype.ext hy'
      rw [hb, Ideal.mem_bot] at hm
      have h0 : y' = 0 := congrArg Subtype.val hm
      exact hy0 (Subtype.ext (by rw [← hy', h0, map_zero]; rfl))
    obtain ⟨a, b, hb, h | h⟩ := HeightOneLocalization.exists_mul_eq_or_inv_mul_eq_of_height_le_one (F := L.FormField) (P.under (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)))
      (HeightOneLocalization.height_under_le_one (HeightOneLocalization.restrictSubalgebraHom_injective L _) P hh) hq0 x'
    · left
      refine HeightOneLocalization.mem_localizationAt_of_mul_eq (L.restrictSubalgebraHom _ a) (L.restrictSubalgebraHom _ b) hb x ?_
      rw [← hx']
      show L.incl x' * L.incl (b : L.FormField) = L.incl (a : L.FormField)
      rw [← map_mul]
      exact congrArg L.incl h
    · right
      refine HeightOneLocalization.mem_localizationAt_of_mul_eq (L.restrictSubalgebraHom _ a) (L.restrictSubalgebraHom _ b) hb _ ?_
      rw [← hx', ← map_inv₀]
      show L.incl x'⁻¹ * L.incl (b : L.FormField) = L.incl (a : L.FormField)
      rw [← map_mul]
      exact congrArg L.incl h
  have hyK : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  refine ⟨hval, fun htop => ?_, fun O' _ hO => ?_⟩
  · have hm : (y : K)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) P := by rw [htop]; trivial
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hPp hm
    refine hb ?_
    have : b = a * y := Subtype.ext (by
      show (b : K) = (a : K) * (y : K)
      rw [← e]; field_simp)
    rw [this]
    exact P.mul_mem_left a hyP
  · by_cases hEq : O' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) P
    · exact Or.inl hEq
    right
    obtain ⟨z, hzO', hzO⟩ : ∃ z ∈ O', z ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) P := by
      by_contra hcon
      push_neg at hcon
      exact hEq (le_antisymm hcon hO)
    have hz0 : z ≠ 0 := fun h => hzO (h ▸ Subalgebra.zero_mem _)
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hPp ((hval z).resolve_left hzO)
    have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
    have haP : a ∈ P := by
      by_contra h
      refine hzO (HeightOneLocalization.mem_localizationAt_of_mul_eq b a h z ?_)
      rw [← e]; field_simp
    have ha0 : (a : K) ≠ 0 := by rw [← e]; exact mul_ne_zero (inv_ne_zero hz0) hb0
    have hainv : (a : K)⁻¹ ∈ O' := by
      have : (a : K)⁻¹ = z * (b : K)⁻¹ := by rw [← e]; field_simp
      rw [this]
      exact O'.mul_mem hzO' (hO (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)))
    rw [eq_top_iff]
    intro t _
    rcases hval t with ht | ht
    · exact hO ht
    by_cases ht0 : t = 0
    · rw [ht0]; exact O'.zero_mem
    obtain ⟨c, d, hd, e2⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hPp ht
    have hd0 : (d : K) ≠ 0 := fun h0 => hd (by rw [show d = 0 from Subtype.ext h0]; exact P.zero_mem)
    have hc0 : c ≠ 0 := by
      intro h
      have : (c : K) = 0 := by rw [h]; rfl
      rw [← e2] at this
      exact mul_ne_zero (inv_ne_zero ht0) hd0 this
    obtain ⟨n, s, u, hs, e3⟩ := HeightOneLocalization.exists_mul_pow_eq_mul_of_height_le_one P hh c a hc0 haP
    have hs0 : (s : K) ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact P.zero_mem)
    have e3' : (s : K) * (a : K) ^ n = (c : K) * (u : K) := congrArg Subtype.val e3
    have h1 : (d : K) = t * (c : K) := by rw [← e2]; field_simp
    have h2 : t = (d : K) * (u : K) * (s : K)⁻¹ * ((a : K)⁻¹) ^ n := by
      calc t = t * ((s : K) * (a : K) ^ n) * ((s : K)⁻¹ * ((a : K)⁻¹) ^ n) := by
            rw [mul_assoc, inv_pow, mul_mul_mul_comm, mul_inv_cancel₀ hs0, mul_inv_cancel₀ (pow_ne_zero n ha0), one_mul, mul_one]
        _ = t * ((c : K) * (u : K)) * ((s : K)⁻¹ * ((a : K)⁻¹) ^ n) := by rw [e3']
        _ = (d : K) * (u : K) * (s : K)⁻¹ * ((a : K)⁻¹) ^ n := by rw [h1]; ring
    rw [h2]
    have hin : ∀ r : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p, (r : K) ∈ O' := fun r => hO (Algebra.subset_adjoin (Or.inl r.2))
    exact O'.mul_mem (O'.mul_mem (O'.mul_mem (hin d) (hin u)) (hO (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩))))
      (O'.pow_mem hainv n)

theorem pointEqInterHeightOneLocalizations_of_rankOneBase {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.PointEqInterHeightOneLocalizations g.vE := by
  classical
  intro K _ _ R x hR hx
  have hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal R := by
    obtain ⟨A, hA, p, hp, rfl⟩ := hR
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_localizationAt_of_isIntegral hp hA.2.2
  have hPIT := fun f hf P hP => principalIdealTheoremAtPoint_valuation g hR f hf P hP
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  have hle : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨L, hch, hs⟩ := HeightOneLocalization.exists_isChartDefinedOverForm_of_finset A hA {x}
  obtain ⟨x', rfl⟩ := hs x (by simp)
  letI a4 : Algebra (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := (L.restrictSubalgebraHom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).toAlgebra
  have i1 : Module.Flat (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := HeightOneLocalization.restrictSubalgebraHom_localizationAt_flat L A hch p hp
  have i2 : IsNoetherianRing (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := HeightOneLocalization.isNoetherianRing_restrictSubalgebra_localizationAt L A hA.1 hch p hp
  have i3 : IsFractionRing (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) L.FormField := HeightOneLocalization.isFractionRing_restrictSubalgebra L A _ hA hch hle
  have i4 : IsIntegrallyClosed (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := HeightOneLocalization.isIntegrallyClosed_restrictSubalgebra L _ hN
  have i5 : IsLocalRing (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := isLocalRing_localizationAt hp
  have i6 : Algebra.HasGoingDown (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := Algebra.HasGoingDown.of_flat
  have key : ∀ q : Ideal (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)), q.IsPrime → q.height = 1 → ∃ a b : L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), b ∉ q ∧
      x' * algebraMap (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) L.FormField b = algebraMap (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) L.FormField a := by
    intro q hq hq1
    obtain ⟨P, hP, hP1, rfl⟩ := HeightOneLocalization.exists_height_one_under_eq (HeightOneLocalization.restrictSubalgebraHom_injective L _) (HeightOneLocalization.isUnit_of_isUnit_restrictSubalgebraHom L _) hPIT q hq1
    have hxP := HeightOneLocalization.mem_localizationAt_comap_of_mem_localizationAt_localizationAt hp hle hP (hx P hP hP1)
    obtain ⟨a, d, had, ha, hd, e⟩ := L.exists_mul_eq_of_mem_restrictSubalgebra_localizationAt A hch (Ideal.comap_isPrime _ P) hxP
    exact ⟨⟨a, hle ha⟩, ⟨d, hle had⟩, hd, e⟩
  obtain ⟨a, ha⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.normalEqInterHeightOneLocalizations (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) L.FormField x' key
  rw [ha]
  exact a.2

end Desingularization.SemistableReduction.LevelIdeals
