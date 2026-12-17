import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeLiftTube
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem toFun_pow (w : LocalSeminorm k L) {x : L} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem isUnitIn_pow_iff {R : Subalgebra k L} {f : L} (hf : f ∈ R) {n : ℕ} (hn : 0 < n) :
    IsUnitIn R (f ^ n) ↔ IsUnitIn R f := by
  constructor
  · intro h
    have hf0 : f ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_pow hn.ne'])
    refine ⟨hf, hf0, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : f⁻¹ = f ^ m * (f ^ (m + 1))⁻¹ := by
      field_simp
      ring
    rw [e]
    exact R.mul_mem (R.pow_mem hf m) h.2.2
  · intro h
    exact ⟨R.pow_mem hf n, pow_ne_zero _ h.2.1, by rw [← inv_pow]; exact R.pow_mem h.2.2 n⟩

theorem isUnitIn_pow {R : Subalgebra k L} {a : L} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) :=
  ⟨R.pow_mem ha.1 n, pow_ne_zero _ ha.2.1, by rw [← inv_pow]; exact R.pow_mem ha.2.2 n⟩

theorem isUnitIn_inv {R : Subalgebra k L} {a : L} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_mul_unit_iff {R : Subalgebra k L} {f u : L} (hf : f ∈ R) (hu : IsUnitIn R u) :
    IsUnitIn R (f * u) ↔ IsUnitIn R f := by
  constructor
  · intro h
    have hf0 : f ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_mul])
    refine ⟨hf, hf0, ?_⟩
    have e : f⁻¹ = u * (f * u)⁻¹ := by
      have := hu.2.1
      field_simp
    rw [e]
    exact R.mul_mem hu.1 h.2.2
  · intro h
    exact CubeVariety.isUnitIn_mul h hu
end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

theorem toFun_le_one_and_lt_one_iff_of_pow_eq (w : LocalSeminorm k K') (w'' : LocalSeminorm k K'') {R₁ : Subalgebra k K''} {r : ℕ} (hr : 0 < r)
    (hc : w.IsCentredAt (comapBase (K := K') R₁)) {f : K''} {h : K'} (hh1 : algebraMap K' K'' h ∈ R₁)
    (hhu : IsUnitIn R₁ (algebraMap K' K'' h) ↔ IsUnitIn R₁ f) (hv : w''.v f ^ r = w.v h) :
    w''.v f ≤ 1 ∧ (w''.v f < 1 ↔ ¬ IsUnitIn R₁ f) := by
  have hhd : h ∈ comapBase (K := K') R₁ := hh1
  obtain ⟨hle, hlt⟩ := hc.2 h hhd
  have hiff : IsUnitIn (comapBase (K := K') R₁) h ↔ IsUnitIn R₁ f :=
    ⟨fun H => hhu.1 (CubeVariety.isUnitIn_algebraMap_of_isUnitIn_comapBase H), fun H => CubeExtension.isUnitIn_comapBase (hhu.2 H)⟩
  constructor
  · rw [← pow_le_one_iff_of_nonneg (w''.nonneg f) hr.ne', hv]; exact hle
  · rw [← pow_lt_one_iff_of_nonneg (w''.nonneg f) hr.ne', hv, hlt, hiff]
end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

theorem mem_point_and_toFun_le_one_of_homogeneous (w : LocalSeminorm k K') (w'' : LocalSeminorm k K'') {T u : K''} {ρ : K'} {r : ℕ} (hr : 0 < r)
    (hres : ∀ g, w''.v (algebraMap K' K'' g) = w.v g) (hRin : ∀ g ∈ w.R, algebraMap K' K'' g ∈ w''.R)
    (hTu : IsUnitIn w''.R T) (hτ : w''.v T ^ r = w.v ρ) (hρ : IsUnitIn w.R ρ)
    (hN : ∀ x : K', IsIntegral w.R x → x ∈ w.R)
    {R₁ : Subalgebra k K''} (hu : IsUnitIn R₁ u) (hρu : algebraMap K' K'' ρ * u = T ^ r)
    (hc : w.IsCentredAt (comapBase (K := K') R₁)) {f : K''} (hf1 : f ∈ R₁) {g : K'} {n : ℕ}
    (hf : f = algebraMap K' K'' g * T ^ n ∨ f * T ^ n = algebraMap K' K'' g) :
    f ∈ w''.R ∧ w''.v f ≤ 1 ∧ (w''.v f < 1 ↔ ¬ IsUnitIn R₁ f) := by
  have hT0 : T ≠ 0 := hTu.2.1
  have hρ0 : ρ ≠ 0 := hρ.2.1
  have hu0 : u ≠ 0 := hu.2.1
  have hcR : ∀ x ∈ comapBase (K := K') R₁, x ∈ w.R := fun x hx => hc.1 hx
  have hgR : ∀ h : K', h ∈ comapBase (K := K') R₁ → ∀ e : K', e ∈ w.R → g ^ r = h * e → g ∈ w.R := by
    intro h hh e he hge
    apply hN
    refine IsIntegral.of_pow hr ?_
    rw [hge]
    exact isIntegral_algebraMap (R := w.R) (A := K') (x := ⟨h * e, w.R.mul_mem (hcR h hh) he⟩)
  have hvρ : w.v ρ ≠ 0 := fun h0 => ((w.supp ρ hρ.1).1 h0) hρ
  rcases hf with hf | hf
  · have hid : algebraMap K' K'' (g ^ r * ρ ^ n) = f ^ r * (u⁻¹) ^ n := by
      have hρ' : algebraMap K' K'' ρ = T ^ r * u⁻¹ := by
        rw [← hρu]; field_simp
      rw [map_mul, map_pow, map_pow, hρ', hf]
      field_simp
      ring
    have hh1 : algebraMap K' K'' (g ^ r * ρ ^ n) ∈ R₁ := by
      rw [hid]; exact R₁.mul_mem (R₁.pow_mem hf1 r) (R₁.pow_mem hu.2.2 n)
    have hgw : g ∈ w.R := hgR _ hh1 ((ρ⁻¹) ^ n) (w.R.pow_mem hρ.2.2 n)
      (by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ0, one_pow, mul_one])
    have hfw : f ∈ w''.R := by rw [hf]; exact w''.R.mul_mem (hRin g hgw) (w''.R.pow_mem hTu.1 n)
    refine ⟨hfw, toFun_le_one_and_lt_one_iff_of_pow_eq w w'' hr hc hh1 ?_ ?_⟩
    · rw [hid, isUnitIn_mul_unit_iff (R₁.pow_mem hf1 r) (isUnitIn_pow (isUnitIn_inv hu) n),
        isUnitIn_pow_iff hf1 hr]
    · rw [hf, w''.mul _ (hRin g hgw) _ (w''.R.pow_mem hTu.1 n), toFun_pow w'' hTu.1, hres,
        w.mul _ (w.R.pow_mem hgw r) _ (w.R.pow_mem hρ.1 n), toFun_pow w hgw, toFun_pow w hρ.1, ← hτ]
      ring
  · have hid : algebraMap K' K'' (g ^ r * (ρ⁻¹) ^ n) = f ^ r * u ^ n := by
      have hρ' : algebraMap K' K'' ρ = T ^ r * u⁻¹ := by
        rw [← hρu]; field_simp
      rw [map_mul, map_pow, map_pow, map_inv₀, hρ', ← hf]
      have e1 : T ^ (n * r) * T⁻¹ ^ (n * r) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hT0, one_pow]
      field_simp
      linear_combination (f ^ r * u ^ n) * e1
    have hh1 : algebraMap K' K'' (g ^ r * (ρ⁻¹) ^ n) ∈ R₁ := by
      rw [hid]; exact R₁.mul_mem (R₁.pow_mem hf1 r) (R₁.pow_mem hu.1 n)
    have hgw : g ∈ w.R := hgR _ hh1 (ρ ^ n) (w.R.pow_mem hρ.1 n)
      (by rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ0, one_pow, mul_one])
    have hf' : f = algebraMap K' K'' g * (T⁻¹) ^ n := by
      rw [← hf, mul_assoc, ← mul_pow, mul_inv_cancel₀ hT0, one_pow, mul_one]
    have hfw : f ∈ w''.R := by rw [hf']; exact w''.R.mul_mem (hRin g hgw) (w''.R.pow_mem hTu.2.2 n)
    refine ⟨hfw, toFun_le_one_and_lt_one_iff_of_pow_eq w w'' hr hc hh1 ?_ ?_⟩
    · rw [hid, isUnitIn_mul_unit_iff (R₁.pow_mem hf1 r) (isUnitIn_pow hu n), isUnitIn_pow_iff hf1 hr]
    · have h1 : w''.v f * w''.v T ^ n = w.v g := by
        rw [← toFun_pow w'' hTu.1, ← w''.mul _ hfw _ (w''.R.pow_mem hTu.1 n), hf, hres]
      have h2 : w.v (ρ⁻¹) = (w.v ρ)⁻¹ := by
        have := w.mul _ hρ.1 _ hρ.2.2
        rw [mul_inv_cancel₀ hρ0, w.one] at this
        exact eq_inv_of_mul_eq_one_right this.symm
      rw [w.mul _ (w.R.pow_mem hgw r) _ (w.R.pow_mem hρ.2.2 n), toFun_pow w hgw, toFun_pow w hρ.2.2, h2, ← h1,
        ← hτ, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm r n]
      have hτ0 : w''.v T ≠ 0 := by
        intro h0; rw [h0, zero_pow hr.ne'] at hτ; exact hvρ hτ.symm
      field_simp
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
