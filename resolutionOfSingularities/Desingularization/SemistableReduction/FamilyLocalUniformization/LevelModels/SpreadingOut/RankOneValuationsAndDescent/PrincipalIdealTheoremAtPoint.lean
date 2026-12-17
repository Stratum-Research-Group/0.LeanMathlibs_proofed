import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ComapSubalgebraFlatness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RankOneValuationDefs
import Desingularization.SemistableReduction.LogChartAlgebra.NormalIntersectionHeightOne
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace HeightOneLocalization
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_localizationAt_of_mul_eq {R : Subalgebra g.vE.integer K} {P : Ideal R} (a b : R) (hb : b ∉ P) (x : K) (h : x * b = a) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R P := by
  have hb0 : (b : K) ≠ 0 := fun h0 => hb (by
    rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
  have : x = a * (b : K)⁻¹ := by rw [← h, mul_inv_cancel_right₀ hb0]
  rw [this]
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2)) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem mem_localizationAt_of_mem_localizationAt_localizationAt {A : Subalgebra g.vE.integer K} {p : Ideal A} (hp : p.IsPrime) (hle : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
    {P : Ideal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)} (hP : P.IsPrime) {x : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) P) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A (P.comap (Subalgebra.inclusion hle).toRingHom) := by
  obtain ⟨r, s, hs, e⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hP hx
  obtain ⟨a, b, hb, e1⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hp r.2
  obtain ⟨c, d, hd, e2⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hp s.2
  have hunit : ∀ t : A, t ∉ p → (Subalgebra.inclusion hle t) ∉ P := by
    intro t ht hmem
    have ht0 : (t : K) ≠ 0 := fun h0 => ht (by rw [show t = 0 from Subtype.ext h0]; exact p.zero_mem)
    refine hP.ne_top (Ideal.eq_top_of_isUnit_mem P hmem ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ _).mpr ⟨ht0, ?_⟩))
    exact Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)
  have hc : Subalgebra.inclusion hle c ∉ P := by
    intro hmem
    have : s * Subalgebra.inclusion hle d = Subalgebra.inclusion hle c := Subtype.ext e2
    rw [← this] at hmem
    exact (hP.mem_or_mem hmem).elim hs (hunit d hd)
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.mem_localizationAt_of_mul_eq (a * d) (b * c) (fun hmem => ?_) x ?_
  · have : Subalgebra.inclusion hle b * Subalgebra.inclusion hle c ∈ P := by
      have h2 : Subalgebra.inclusion hle (b * c) ∈ P := hmem
      rwa [map_mul] at h2
    exact (hP.mem_or_mem this).elim (hunit b hb) hc
  · show x * ((b : K) * (c : K)) = (a : K) * (d : K)
    rw [← e1, ← e2, ← e]
    ring

end HeightOneLocalization

theorem principalIdealTheoremAtPoint_valuedGround {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.PrincipalIdealTheoremAtPoint g.vE := by
  classical
  intro K _ _ R hR f _ P hP
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  refine Desingularization.SemistableReduction.LevelSubrings.HeightOneLocalization.height_le_one_of_forall_exists_goingDownNoetherianDomain (fun a b c => ?_) f P hP
  obtain ⟨L, hch, hs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.exists_functionFieldForm_isChartDefinedOver A hA {(a : K), (b : K), (c : K)}
  have key : ∀ t : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p, (t : K) ∈ ({(a : K), (b : K), (c : K)} : Finset K) →
      t ∈ Set.range (algebraMap (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.levelAtLocalization L A hA.1 hch p hp).T (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
    intro t ht
    obtain ⟨y, hy⟩ := hs t ht
    exact ⟨⟨y, by show L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p; rw [hy]; exact t.2⟩, Subtype.ext hy⟩
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.levelAtLocalization L A hA.1 hch p hp, key a (by simp), key b (by simp), key c (by simp)⟩

theorem localizationHeightLeOneIsRankOne_valuedGround {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalizationHeightLeOneIsRankOne g.vE := by
  classical
  intro K _ _ R hR P hPp hh hP0
  have hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal R := ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).pt hR).2.1
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  have hle : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨y, hyP, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hval : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsValuationSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) P) := by
    intro x
    obtain ⟨L, hch, hs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.exists_functionFieldForm_isChartDefinedOver A hA {x, (y : K)}
    obtain ⟨x', hx'⟩ := hs x (by simp)
    obtain ⟨y', hy'⟩ := hs y (by simp)
    letI a4 : Algebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := (L.comapSubalgebraHom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).toAlgebra
    have i1 : Module.Flat (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.flat_comapSubalgebraHom_localizationAt L A hch p hp
    have i2 : IsNoetherianRing (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.isNoetherianRing_comapSubalgebra_localizationAt L A hA.1 hch p hp
    have i3 : IsFractionRing (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) L.formField := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.isFractionRing_comapSubalgebra_of_le L A _ hA hch hle
    have i4 : IsIntegrallyClosed (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.isIntegrallyClosed_comapSubalgebra_of_isNormal L _ hN
    have i6 : Algebra.HasGoingDown (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := Algebra.HasGoingDown.of_flat
    have hq0 : P.under (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) ≠ ⊥ := by
      intro hb
      have hm : (⟨y', by show L.incl y' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p; rw [hy']; exact y.2⟩ : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) ∈
          P.under (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
        show (⟨L.incl y', _⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∈ P
        convert hyP using 1
        exact Subtype.ext hy'
      rw [hb, Ideal.mem_bot] at hm
      have h0 : y' = 0 := congrArg Subtype.val hm
      exact hy0 (Subtype.ext (by rw [← hy', h0, map_zero]; rfl))
    obtain ⟨a, b, hb, h | h⟩ := Desingularization.SemistableReduction.LevelSubrings.HeightOneLocalization.exists_mul_eq_or_inv_mul_eq_of_height_le_one (F := L.formField) (P.under (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)))
      (Desingularization.SemistableReduction.LevelSubrings.HeightOneLocalization.height_under_le_one (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.comapSubalgebraHom_injective L _) P hh) hq0 x'
    · left
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.mem_localizationAt_of_mul_eq (L.comapSubalgebraHom _ a) (L.comapSubalgebraHom _ b) hb x ?_
      rw [← hx']
      show L.incl x' * L.incl (b : L.formField) = L.incl (a : L.formField)
      rw [← map_mul]
      exact congrArg L.incl h
    · right
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.mem_localizationAt_of_mul_eq (L.comapSubalgebraHom _ a) (L.comapSubalgebraHom _ b) hb _ ?_
      rw [← hx', ← map_inv₀]
      show L.incl x'⁻¹ * L.incl (b : L.formField) = L.incl (a : L.formField)
      rw [← map_mul]
      exact congrArg L.incl h
  have hyK : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  refine ⟨hval, fun htop => ?_, fun O' _ hO => ?_⟩
  · have hm : (y : K)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) P := by rw [htop]; trivial
    obtain ⟨a, b, hb, e⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hPp hm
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
    obtain ⟨a, b, hb, e⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hPp ((hval z).resolve_left hzO)
    have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
    have haP : a ∈ P := by
      by_contra h
      refine hzO (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.mem_localizationAt_of_mul_eq b a h z ?_)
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
    obtain ⟨c, d, hd, e2⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hPp ht
    have hd0 : (d : K) ≠ 0 := fun h0 => hd (by rw [show d = 0 from Subtype.ext h0]; exact P.zero_mem)
    have hc0 : c ≠ 0 := by
      intro h
      have : (c : K) = 0 := by rw [h]; rfl
      rw [← e2] at this
      exact mul_ne_zero (inv_ne_zero ht0) hd0 this
    obtain ⟨n, s, u, hs, e3⟩ := Desingularization.SemistableReduction.LevelSubrings.HeightOneLocalization.exists_mul_pow_eq_mul_of_height_le_one P hh c a hc0 haP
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

theorem pointEqInterHeightOneLocalizations_valuedGround {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.PointEqInterHeightOneLocalizations g.vE := by
  classical
  intro K _ _ R x hR hx
  have hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal R := ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).pt hR).2.1
  have hPIT := fun f hf P hP => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.principalIdealTheoremAtPoint_valuedGround g hR f hf P hP
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  have hle : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨L, hch, hs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.exists_functionFieldForm_isChartDefinedOver A hA {x}
  obtain ⟨x', rfl⟩ := hs x (by simp)
  letI a4 : Algebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := (L.comapSubalgebraHom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).toAlgebra
  have i1 : Module.Flat (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.flat_comapSubalgebraHom_localizationAt L A hch p hp
  have i2 : IsNoetherianRing (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.isNoetherianRing_comapSubalgebra_localizationAt L A hA.1 hch p hp
  have i3 : IsFractionRing (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) L.formField := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.isFractionRing_comapSubalgebra_of_le L A _ hA hch hle
  have i4 : IsIntegrallyClosed (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.isIntegrallyClosed_comapSubalgebra_of_isNormal L _ hN
  have i5 : IsLocalRing (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_localizationAt hp
  have i6 : Algebra.HasGoingDown (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := Algebra.HasGoingDown.of_flat
  have key : ∀ q : Ideal (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)), q.IsPrime → q.height = 1 → ∃ a b : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), b ∉ q ∧
      x' * algebraMap (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) L.formField b = algebraMap (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) L.formField a := by
    intro q hq hq1
    obtain ⟨P, hP, hP1, rfl⟩ := Desingularization.SemistableReduction.LevelSubrings.HeightOneLocalization.exists_height_eq_one_under_eq_of_hasGoingDown (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.comapSubalgebraHom_injective L _) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.isUnit_of_isUnit_comapSubalgebraHom L _) hPIT q hq1
    have hxP := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.mem_localizationAt_of_mem_localizationAt_localizationAt hp hle hP (hx P hP hP1)
    obtain ⟨a, d, had, ha, hd, e⟩ := L.exists_mul_eq_of_mem_comapSubalgebra_localizationAt A hch (Ideal.comap_isPrime _ P) hxP
    exact ⟨⟨a, hle ha⟩, ⟨d, hle had⟩, hd, e⟩
  obtain ⟨a, ha⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.normalEqInfLocalizationsHeightOne (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) L.formField x' key
  rw [ha]
  exact a.2

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
