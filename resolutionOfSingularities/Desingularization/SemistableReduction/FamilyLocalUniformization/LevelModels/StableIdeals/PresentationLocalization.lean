import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelChartsOfLocalization
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.MvPolynomial.Localization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks]

theorem mem_away_iff {A : Subalgebra kk Ks} {h : Ks} (hh : h ∈ A) (h0 : h ≠ 0) {x : Ks} :
    x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A h ↔ ∃ n : ℕ, h ^ n * x ∈ A := by
  constructor
  · intro hx
    refine Algebra.adjoin_induction (p := fun x _ => ∃ n : ℕ, h ^ n * x ∈ A) ?_ ?_ ?_ ?_ hx
    · rintro x (hx | hx)
      · exact ⟨0, by simp only [pow_zero, one_mul]; exact hx⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact A.one_mem⟩
    · intro c; exact ⟨0, by simpa using A.algebraMap_mem c⟩
    · rintro x y - - ⟨n, hn⟩ ⟨m, hm⟩
      refine ⟨n + m, ?_⟩
      have e : h ^ (n + m) * (x + y) = h ^ m * (h ^ n * x) + h ^ n * (h ^ m * y) := by ring
      rw [e]; exact A.add_mem (A.mul_mem (A.pow_mem hh m) hn) (A.mul_mem (A.pow_mem hh n) hm)
    · rintro x y - - ⟨n, hn⟩ ⟨m, hm⟩
      refine ⟨n + m, ?_⟩
      have e : h ^ (n + m) * (x * y) = (h ^ n * x) * (h ^ m * y) := by ring
      rw [e]; exact A.mul_mem hn hm
  · rintro ⟨n, hn⟩
    have e : x = (h⁻¹) ^ n * (h ^ n * x) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
    rw [e]
    have hi : h⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A h := Algebra.subset_adjoin (Or.inr rfl)
    have hn' : h ^ n * x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A h := Algebra.subset_adjoin (Or.inl hn)
    exact (Desingularization.SemistableReduction.BirationalAlgebra.away A h).mul_mem ((Desingularization.SemistableReduction.BirationalAlgebra.away A h).pow_mem hi n) hn'
end

theorem presAlgLocalizes : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalPresentationIsAlgebraicOnAway.{u} := by
  intro kk Ks _ _ _ p A₀ h hA hh h0 hτh
  obtain ⟨hT, B', s, t, hB, hsX, htX, hsC, htC, hse, hte, hres⟩ := hA
  have hA01 : A₀ ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hi : h⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h := Algebra.subset_adjoin (Or.inr rfl)
  have e1 : (C h : MvPowerSeries (Fin p.N) Ks) * C h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  have ek : ∀ k : ℕ, (C h : MvPowerSeries (Fin p.N) Ks) ^ k * (C h⁻¹) ^ k = 1 := fun k => by rw [← mul_pow, e1, one_pow]
  have hCh : (C h : MvPowerSeries (Fin p.N) Ks) ∈ B' := by rw [← hsC ⟨h, hh⟩]; exact (s _).2
  let B'' : Subalgebra kk (MvPowerSeries (Fin p.N) Ks) := Algebra.adjoin kk ((B' : Set _) ∪ {C h⁻¹})
  have hBB : B' ≤ B'' := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hChi : (C h⁻¹ : MvPowerSeries (Fin p.N) Ks) ∈ B'' := Algebra.subset_adjoin (Or.inr rfl)
  have hform : ∀ x ∈ B'', ∃ b ∈ B', ∃ k : ℕ, x = b * (C h⁻¹) ^ k := by
    intro x hx
    refine Algebra.adjoin_induction (p := fun x _ => ∃ b ∈ B', ∃ k : ℕ, x = b * (C h⁻¹) ^ k) ?_ ?_ ?_ ?_ hx
    · rintro x (hx | hx)
      · exact ⟨x, hx, 0, by simp⟩
      · rw [Set.mem_singleton_iff] at hx; exact ⟨1, B'.one_mem, 1, by rw [hx]; simp⟩
    · intro c; exact ⟨_, B'.algebraMap_mem c, 0, by simp⟩
    · rintro x y - - ⟨b, hb, k, rfl⟩ ⟨b', hb', k', rfl⟩
      refine ⟨b * (C h) ^ k' + b' * (C h) ^ k, B'.add_mem (B'.mul_mem hb (B'.pow_mem hCh _))
        (B'.mul_mem hb' (B'.pow_mem hCh _)), k + k', ?_⟩
      rw [pow_add]
      linear_combination (-(b * (C h⁻¹) ^ k)) * ek k' + (-(b' * (C h⁻¹) ^ k')) * ek k
    · rintro x y - - ⟨b, hb, k, rfl⟩ ⟨b', hb', k', rfl⟩
      exact ⟨b * b', B'.mul_mem hb hb', k + k', by rw [pow_add]; ring⟩
  refine ⟨hA01 hT, B'', ?_⟩
  let h₀ : A₀ := ⟨h, hh⟩
  let alg01 : Algebra A₀ (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h) := (Subalgebra.inclusion hA01).toRingHom.toAlgebra
  have hal01 : ∀ a : A₀, ((algebraMap A₀ (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h) a : Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h) : Ks) = a := fun a => rfl
  have loc01 : IsLocalization.Away h₀ (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h) := by
    rw [IsLocalization.Away, isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨h⁻¹ ^ n, Subalgebra.pow_mem _ hi n⟩, Subtype.ext ?_⟩
      show ((h₀ ^ n : A₀) : Ks) * h⁻¹ ^ n = 1
      rw [SubmonoidClass.coe_pow, ← mul_pow, mul_inv_cancel₀ h0, one_pow]
    · rintro ⟨z, hz⟩
      obtain ⟨n, hn⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_away_iff hh h0).1 hz
      refine ⟨(⟨h ^ n * z, hn⟩, ⟨h₀ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      show z * ((h₀ ^ n : A₀) : Ks) = h ^ n * z
      rw [SubmonoidClass.coe_pow]; ring
    · intro x y hxy
      have e0 := congrArg Subtype.val hxy
      have e : x = y := Subtype.ext e0
      exact ⟨1, by rw [e]⟩
  let algR : Algebra (MvPolynomial (Fin p.N) A₀) (MvPolynomial (Fin p.N) (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h)) :=
    MvPolynomial.algebraMvPolynomial
  have locR : IsLocalization.Away (MvPolynomial.C h₀ : MvPolynomial (Fin p.N) A₀)
      (MvPolynomial (Fin p.N) (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h)) := by
    have := MvPolynomial.isLocalization (σ := Fin p.N) (Submonoid.powers h₀) (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h)
    rwa [Submonoid.map_powers] at this
  let algB : Algebra B' B'' := (Subalgebra.inclusion hBB).toRingHom.toAlgebra
  have halB : ∀ b : B', ((algebraMap B' B'' b : B'') : MvPowerSeries (Fin p.N) Ks) = b := fun b => rfl
  have hsh : ((s (MvPolynomial.C h₀) : B') : MvPowerSeries (Fin p.N) Ks) = C h := hsC h₀
  have hth : ((t (MvPolynomial.C h₀) : B') : MvPowerSeries (Fin p.N) Ks) = C h := by rw [htC h₀]; exact hτh
  have locB : IsLocalization.Away (s (MvPolynomial.C h₀)) B'' := by
    rw [IsLocalization.Away, isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨(C h⁻¹) ^ n, B''.pow_mem hChi n⟩, Subtype.ext ?_⟩
      show ((s (MvPolynomial.C h₀) ^ n : B') : MvPowerSeries (Fin p.N) Ks) * (C h⁻¹) ^ n = 1
      rw [SubmonoidClass.coe_pow, hsh, ek]
    · rintro ⟨z, hz⟩
      obtain ⟨b, hb, k, rfl⟩ := hform z hz
      refine ⟨(⟨b, hb⟩, ⟨s (MvPolynomial.C h₀) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      show b * (C h⁻¹) ^ k * ((s (MvPolynomial.C h₀) ^ k : B') : MvPowerSeries (Fin p.N) Ks) = b
      rw [SubmonoidClass.coe_pow, hsh, mul_assoc, mul_comm ((C h⁻¹) ^ k), ek, mul_one]
    · intro x y hxy
      have e0 := congrArg Subtype.val hxy
      have e : x = y := Subtype.ext e0
      exact ⟨1, by rw [e]⟩
  have hst : t (MvPolynomial.C h₀) = s (MvPolynomial.C h₀) := Subtype.ext (by rw [hth, hsh])
  have locB' : IsLocalization.Away (t (MvPolynomial.C h₀)) B'' := by rw [hst]; exact locB
  let s'' : MvPolynomial (Fin p.N) (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h) →+* B'' :=
    IsLocalization.Away.map (MvPolynomial (Fin p.N) (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h)) B'' s (MvPolynomial.C h₀)
  let t'' : MvPolynomial (Fin p.N) (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h) →+* B'' :=
    IsLocalization.Away.map (MvPolynomial (Fin p.N) (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h)) B'' t (MvPolynomial.C h₀)
  have hsm : ∀ x, s'' (algebraMap _ _ x) = algebraMap B' B'' (s x) := fun x => IsLocalization.map_eq _ _
  have htm : ∀ x, t'' (algebraMap _ _ x) = algebraMap B' B'' (t x) := fun x => IsLocalization.map_eq _ _
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin p.N) (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h)) =
      algebraMap (MvPolynomial (Fin p.N) A₀) _ (MvPolynomial.X i) := fun i => by
    rw [MvPolynomial.algebraMap_def, MvPolynomial.map_X]
  have hCa : ∀ a : A₀, (MvPolynomial.C (algebraMap A₀ (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h) a) : MvPolynomial (Fin p.N) (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h)) =
      algebraMap (MvPolynomial (Fin p.N) A₀) _ (MvPolynomial.C a) := fun a => by
    rw [MvPolynomial.algebraMap_def, MvPolynomial.map_C]
  have hCsplit : ∀ a : Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h, ∃ (n : ℕ) (a₀ : A₀), (a₀ : Ks) = h ^ n * a ∧
      (MvPolynomial.C (algebraMap A₀ (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h) h₀) ^ n * MvPolynomial.C a : MvPolynomial (Fin p.N) (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h)) =
      MvPolynomial.C (algebraMap A₀ (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h) a₀) := by
    rintro ⟨a, ha⟩
    obtain ⟨n, hn⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_away_iff hh h0).1 ha
    refine ⟨n, ⟨_, hn⟩, rfl, ?_⟩
    rw [← map_pow, ← map_mul]; congr 1
  have hunit : IsUnit ((C h : MvPowerSeries (Fin p.N) Ks)) := ⟨⟨C h, C h⁻¹, e1, by rw [mul_comm]; exact e1⟩, rfl⟩
  have hsC'' : ∀ a : Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h, ((s'' (MvPolynomial.C a) : B'') : MvPowerSeries (Fin p.N) Ks) = C (a : Ks) := by
    intro a
    obtain ⟨n, a₀, ha₀, he⟩ := hCsplit a
    have e2 := congrArg (fun z => ((s'' z : B'') : MvPowerSeries (Fin p.N) Ks)) he
    simp only [map_mul, map_pow, hCa, hsm, Subalgebra.coe_mul, SubmonoidClass.coe_pow, halB, hsC] at e2
    refine (hunit.pow n).mul_left_cancel ?_
    rw [e2, ha₀, map_mul, map_pow]
  have htC'' : ∀ a : Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h, ((t'' (MvPolynomial.C a) : B'') : MvPowerSeries (Fin p.N) Ks) = p.τ (a : Ks) := by
    intro a
    obtain ⟨n, a₀, ha₀, he⟩ := hCsplit a
    have e2 := congrArg (fun z => ((t'' z : B'') : MvPowerSeries (Fin p.N) Ks)) he
    simp only [map_mul, map_pow, hCa, htm, Subalgebra.coe_mul, SubmonoidClass.coe_pow, halB, htC] at e2
    have hh0 : p.τ ((h₀ : A₀) : Ks) = C h := hτh
    rw [hh0] at e2
    refine (hunit.pow n).mul_left_cancel ?_
    rw [e2, ha₀, map_mul, map_pow, hτh]
  refine ⟨s'', t'', fun b hb => ?_, fun i => ?_, fun i => ?_, hsC'', htC'',
    RingHom.Etale.propertyIsLocal.localizationAwayPreserves s _ _ _ hse,
    RingHom.Etale.propertyIsLocal.localizationAwayPreserves t _ _ _ hte, ?_⟩
  · obtain ⟨x, hx, k, rfl⟩ := hform b hb
    refine Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.hasCoeffsIn_mul _ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.hasCoeffsIn_mono hA01 (hB x hx)) ?_
    rw [← map_pow]; intro d; rw [coeff_C]
    split_ifs
    · exact Subalgebra.pow_mem _ hi k
    · exact Subalgebra.zero_mem _
  · rw [hX, hsm]; exact hsX i
  · rw [hX, htm]; exact htX i
  · intro q hq hqT b
    let q' : Ideal B' := q.comap (algebraMap B' B'')
    have hq' : q'.IsPrime := Ideal.IsPrime.comap _
    have hq'T : ∀ b' : B', (b' : MvPowerSeries (Fin p.N) Ks) = C p.T → b' ∈ q' := fun b' hb' => hqT _ hb'
    obtain ⟨x, hx, k, hbx⟩ := hform b b.2
    obtain ⟨⟨n, d, hd, hnd⟩, ⟨n', d', hd', hnd'⟩⟩ := hres q' hq' hq'T ⟨x, hx⟩
    have hu : ∀ z : B'', ((z : MvPowerSeries (Fin p.N) Ks) = C h) → z ^ k ∉ q := by
      intro z hz hzq
      apply hq.ne_top
      rw [Ideal.eq_top_iff_one]
      have : (1 : B'') = z ^ k * ⟨(C h⁻¹) ^ k, B''.pow_mem hChi k⟩ := Subtype.ext (by
        show (1 : MvPowerSeries (Fin p.N) Ks) = (z : MvPowerSeries (Fin p.N) Ks) ^ k * (C h⁻¹) ^ k
        rw [hz, ek])
      rw [this]; exact q.mul_mem_right _ hzq
    have hCh₁ : ∀ (f : MvPolynomial (Fin p.N) A₀ →+* B'), (((f (MvPolynomial.C h₀) : B') : MvPowerSeries (Fin p.N) Ks) = C h) →
        ((algebraMap B' B'' (f (MvPolynomial.C h₀)) : B'') : MvPowerSeries (Fin p.N) Ks) = C h := fun f hf => hf
    refine ⟨⟨algebraMap _ _ n, algebraMap _ _ d * (MvPolynomial.C (algebraMap A₀ (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h) h₀)) ^ k, ?_, ?_⟩,
      ⟨algebraMap _ _ n', algebraMap _ _ d' * (MvPolynomial.C (algebraMap A₀ (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ h) h₀)) ^ k, ?_, ?_⟩⟩
    · simp only [map_mul, map_pow, hsm, hCa]
      intro hm
      rcases hq.mem_or_mem hm with h1 | h1
      · exact hd h1
      · exact hu _ (hCh₁ s hsh) h1
    · simp only [map_mul, map_pow, hsm, hCa]
      have e3 : algebraMap B' B'' (s d) * algebraMap B' B'' (s (MvPolynomial.C h₀)) ^ k * b - algebraMap B' B'' (s n) =
          algebraMap B' B'' (s d * ⟨x, hx⟩ - s n) := Subtype.ext (by
        simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, SubmonoidClass.coe_pow, halB, hsh, hbx]
        linear_combination ((s d : MvPowerSeries (Fin p.N) Ks) * x) * ek k)
      rw [e3]; exact hnd
    · simp only [map_mul, map_pow, htm, hCa]
      intro hm
      rcases hq.mem_or_mem hm with h1 | h1
      · exact hd' h1
      · exact hu _ (hCh₁ t hth) h1
    · simp only [map_mul, map_pow, htm, hCa]
      have e3 : algebraMap B' B'' (t d') * algebraMap B' B'' (t (MvPolynomial.C h₀)) ^ k * b - algebraMap B' B'' (t n') =
          algebraMap B' B'' (t d' * ⟨x, hx⟩ - t n') := Subtype.ext (by
        simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, SubmonoidClass.coe_pow, halB, hth, hbx]
        linear_combination ((t d' : MvPowerSeries (Fin p.N) Ks) * x) * ek k)
      rw [e3]; exact hnd'

theorem existsLevelCharts_of_levelFrameRestrictsToUnitLocus {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties kk) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties kk)
    (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription kk) (hBS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE)
    (hCL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelChartOfChart g) (hCS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsUnitCoverByCharts g) (hSh : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrameRestrictsToUnitLocus g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelCharts g :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelCharts_of_presAlgLocalizes hB hV hI hN hBS hVS hCL Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.presAlgLocalizes hCS hSh

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
