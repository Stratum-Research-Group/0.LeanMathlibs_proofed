import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.Taylor
import LargeCharacteristic.CentreIdealFacts

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

universe u

variable {p N : ℕ} [Fact p.Prime] {ζ ι : Type*} {k : Type u} [Fintype ζ] [Field k] [CharP k p]
  (F : MonicSystem (MvPowerSeries ζ k) ι)

omit [Fintype ζ] in

theorem riTay_seriesMaximalIdeal_le_span {σ : Type*} [Fintype σ] :
    seriesMaximalIdeal σ k ≤ Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ k)) := by
  classical
  intro h hh
  have hU : ∀ b c : σ →₀ ℕ, b ∈ {b : σ →₀ ℕ | b ≠ 0} → b ≤ c → c ∈ {b : σ →₀ ℕ | b ≠ 0} := by
    intro b c hb hbc hc
    rw [hc] at hbc
    exact hb (nonpos_iff_eq_zero.1 hbc)
  have h1 : h ∈ Ideal.span ((fun b => (MvPowerSeries.monomial b (1 : k) : MvPowerSeries σ k)) ''
      {b : σ →₀ ℕ | b ≠ 0}) := by
    refine (centreIdeal_mem_span_monomial_iff hU h).2 fun b hb hb0 => hb ?_
    rw [hb0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact mem_seriesMaximalIdeal.1 hh
  refine (Ideal.span_le.2 ?_) h1
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hb
  have ht' : b t ≠ 0 := by simpa using ht
  have e : (MvPowerSeries.monomial b (1 : k) : MvPowerSeries σ k) =
      MvPowerSeries.X t * MvPowerSeries.monomial (b - Finsupp.single t 1) 1 := by
    rw [← pow_one (MvPowerSeries.X t), MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
      one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ht'))]
  show (MvPowerSeries.monomial b (1 : k) : MvPowerSeries σ k) ∈ _
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨t, rfl⟩)

theorem riTay_coeff_single_mul_X {τ R : Type*} [CommRing R] [DecidableEq τ] (a : MvPowerSeries τ R) (i t : τ) :
    MvPowerSeries.coeff (Finsupp.single t 1) (a * MvPowerSeries.X i) =
      if i = t then MvPowerSeries.constantCoeff a else 0 := by
  rw [show (MvPowerSeries.X i : MvPowerSeries τ R) = MvPowerSeries.monomial (Finsupp.single i 1) 1
    from rfl, MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases h : i = t
  · subst h
    simp
  · rw [if_neg h, if_neg]
    rw [Finsupp.single_le_iff]
    simp [Ne.symm h]

section TayMap

variable {β σ' : Type*} {k' : Type u} [Field k'] {j : k →+* k'} {b : β → k}
    {s : Set β} [Fintype s] [Fintype σ']
    {θ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) k'}

omit [Fact p.Prime] [CharP k p] in

theorem riTay_map_mem_span (hθ : IsTayMap p j b s θ) {g : MvPowerSeries ζ k}
    (hg : MvPowerSeries.constantCoeff g = 0) :
    θ g ∈ Ideal.span (Set.range fun z : ζ =>
      (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ (s ⊕ σ')) k')) := by
  have h1 := Ideal.mem_map_of_mem θ
    (riTay_seriesMaximalIdeal_le_span (σ := ζ) (k := k) (mem_seriesMaximalIdeal.2 hg))
  rw [Ideal.map_span, ← Set.range_comp] at h1
  convert h1 using 3
  funext z
  exact (hθ.apply_X z).symm

omit [Fact p.Prime] [CharP k p] in

theorem riTay_constantCoeff_map (hθ : IsTayMap p j b s θ) (g : MvPowerSeries ζ k) :
    MvPowerSeries.constantCoeff (θ g) = j (MvPowerSeries.constantCoeff g) := by
  obtain ⟨T, hT, hθC⟩ := hθ.exists_taylor
  have hspan : ∀ x ∈ Ideal.span (Set.range fun z : ζ =>
      (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ (s ⊕ σ')) k')),
      MvPowerSeries.constantCoeff x = 0 := by
    intro x hx
    have : Ideal.span (Set.range fun z : ζ =>
        (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ (s ⊕ σ')) k')) ≤
        RingHom.ker (MvPowerSeries.constantCoeff (σ := ζ ⊕ (s ⊕ σ')) (R := k')) := by
      rw [Ideal.span_le]
      rintro _ ⟨z, rfl⟩
      exact MvPowerSeries.constantCoeff_X _
    exact this hx
  have hg : g = MvPowerSeries.C (MvPowerSeries.constantCoeff g) +
      (g - MvPowerSeries.C (MvPowerSeries.constantCoeff g)) := by ring
  have h0 : MvPowerSeries.constantCoeff (g - MvPowerSeries.C (MvPowerSeries.constantCoeff g)) = 0 := by
    simp
  rw [hg, map_add, map_add, hspan _ (riTay_map_mem_span hθ h0), add_zero, hθC,
    MvPowerSeries.constantCoeff_map, hT.constantCoeff_apply]
  simp

omit [Fact p.Prime] [CharP k p] in

theorem riTay_linearPart_map (hθ : IsTayMap p j b s θ) {g : MvPowerSeries ζ k}
    (hg : MvPowerSeries.constantCoeff g = 0) (t : ζ ⊕ (s ⊕ σ')) :
    linearPart (θ g) t = Sum.elim (fun z => j (linearPart g z)) (fun _ => 0) t := by
  classical
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1
    (riTay_seriesMaximalIdeal_le_span (σ := ζ) (k := k) (mem_seriesMaximalIdeal.2 hg))
  have hθg : θ g = ∑ z, θ (c z) * MvPowerSeries.X (Sum.inl z) := by
    rw [← hc, map_sum]
    simp only [map_mul, hθ.apply_X]
  rw [hθg]
  unfold linearPart
  rw [map_sum]
  simp only [riTay_coeff_single_mul_X]
  rcases t with z' | x
  · rw [Sum.elim_inl, ← hc, map_sum, map_sum]
    simp only [riTay_coeff_single_mul_X, Sum.inl.injEq]
    simp [riTay_constantCoeff_map hθ, apply_ite j]
  · simp

omit [Fact p.Prime] [CharP k p] in

theorem riTay_isParameters (hθ : IsTayMap p j b s θ) {Y : ζ → MvPowerSeries ζ k}
    (hY : IsParameters Y) :
    IsParameters (Sum.elim (fun z => θ (Y z))
      (fun u => (MvPowerSeries.X (Sum.inr u) : MvPowerSeries (ζ ⊕ (s ⊕ σ')) k'))) := by
  classical
  have hcc : ∀ z, MvPowerSeries.constantCoeff (Y z) = 0 := fun z =>
    mem_seriesMaximalIdeal.1 (hY.mem_maximalIdeal z)
  refine ⟨fun t => ?_, ?_⟩
  · rcases t with z | x
    · exact mem_seriesMaximalIdeal.2 (by rw [Sum.elim_inl, riTay_constantCoeff_map hθ, hcc, map_zero])
    · exact X_mem_seriesMaximalIdeal _
  · set M : Matrix ζ ζ k := Matrix.of fun z z' => linearPart (Y z) z' with hM
    have hMu : IsUnit M.det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
      exact hY.linearIndependent
    have hM' : LinearIndependent k' (j.mapMatrix M).row := by
      rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
      exact hMu.map j
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∀ t', ∑ t, c t * linearPart (Sum.elim (fun z => θ (Y z))
        (fun u => (MvPowerSeries.X (Sum.inr u) : MvPowerSeries (ζ ⊕ (s ⊕ σ')) k')) t) t' = 0 := by
      intro t'
      have := congrFun hc t'
      simpa [Finset.sum_apply] using this
    have hinl : ∀ z, c (Sum.inl z) = 0 := by
      have key : ∑ z, c (Sum.inl z) • (j.mapMatrix M) z = 0 := by
        funext z'
        have := hc' (Sum.inl z')
        rw [Fintype.sum_sum_type] at this
        simp only [Sum.elim_inl, Sum.elim_inr, riTay_linearPart_map hθ (hcc _), linearPart_X] at this
        simpa [Pi.single_apply, hM] using this
      exact Fintype.linearIndependent_iff.1 hM' _ key
    intro t
    rcases t with z | x
    · exact hinl z
    · have := hc' (Sum.inr x)
      rw [Fintype.sum_sum_type] at this
      simp only [Sum.elim_inl, Sum.elim_inr, riTay_linearPart_map hθ (hcc _), linearPart_X,
        hinl] at this
      simpa [Pi.single_apply] using this

omit [Fact p.Prime] [CharP k p] in

theorem riTay_ideal_map (v : Centre ζ k) (v' : Centre (ζ ⊕ (s ⊕ σ')) k')
    (hY : v'.Y = Sum.elim (fun z => θ (v.Y z)) (fun u => MvPowerSeries.X (Sum.inr u)))
    (hw : v'.w = Sum.elim v.w 0) (a : ℝ) : v'.ideal a = (v.ideal a).map θ := by
  classical
  unfold Centre.ideal
  rw [Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨e, he, rfl⟩
    set e₁ : ζ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun z => e (Sum.inl z) with he₁
    have hmon : familyMonomial v'.Y e = θ (familyMonomial v.Y e₁) *
        ∏ x : s ⊕ σ', (MvPowerSeries.X (Sum.inr x) : MvPowerSeries (ζ ⊕ (s ⊕ σ')) k') ^
          e (Sum.inr x) := by
      simp [familyMonomial, hY, Fintype.prod_sum_type, map_prod, map_pow, e₁]
    have hwt : exponentWeight v.w e₁ = exponentWeight v'.w e := by
      simp [exponentWeight, hw, Fintype.sum_sum_type, e₁]
    rw [SetLike.mem_coe, hmon]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, ⟨e₁, hwt ▸ he, rfl⟩, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
    set e' : (ζ ⊕ (s ⊕ σ')) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Sum.elim (fun z => e z) fun _ => 0) with he'
    have hmon : familyMonomial v'.Y e' = θ (familyMonomial v.Y e) := by
      simp [familyMonomial, hY, Fintype.prod_sum_type, map_prod, map_pow, e']
    have hwt : exponentWeight v'.w e' = exponentWeight v.w e := by
      simp [exponentWeight, hw, Fintype.sum_sum_type, e']
    exact Ideal.subset_span ⟨e', hwt ▸ he, hmon⟩

end TayMap

end MonicSystem

end LargeCharacteristic

end
