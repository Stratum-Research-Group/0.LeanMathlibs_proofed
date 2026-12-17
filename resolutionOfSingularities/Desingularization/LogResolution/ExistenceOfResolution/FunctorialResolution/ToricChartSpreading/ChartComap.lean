import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.LocalRingMaps
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.ChartComap

section
universe u

section
variable {k K₀ K : Type u} [CommRing k] [Field K₀] [Field K] [Algebra k K₀] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.map_monomial (φ : K₀ →ₐ[k] K) {r : ℕ} (e₀ : Fin r → K₀ˣ) (e : Fin r → Kˣ)
    (he : ∀ i, φ (e₀ i) = e i) (q : Fin r → ℤ) : φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₀ q) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, he]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.monomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (a - b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a / _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val, Pi.sub_apply]
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_sub₀ (Units.ne_zero _) _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.monomial_single_one {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (Pi.single i 1) = e i := by
  classical
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_eq_sub_of_addSubgroup_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (v : Fin r → ℤ) : ∃ a ∈ Q, ∃ b ∈ Q, v = a - b := by
  have hv : v ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hQ ▸ AddSubgroup.mem_top v
  induction hv using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, zero_mem Q, (sub_zero x).symm⟩
  | zero => exact ⟨0, zero_mem Q, 0, zero_mem Q, (sub_zero 0).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨a + c, add_mem ha hc, b + d, add_mem hb hd, by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_coordinate_eq_div {p : ℕ} {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (i : Fin r) : ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ (e i : K) = a / b := by
  obtain ⟨a, ha, b, hb, hab⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_eq_sub_of_addSubgroup_closure_eq_top T.toric.2.2 (Pi.single i 1)
  have hm : ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ A := fun q hq => by
    have h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ Set.range T.σ := ⟨_, T.σmono ⟨q, hq⟩⟩
    rw [T.range] at h
    exact h
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a, hm a ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b, hm b hb, Units.ne_zero _, ?_⟩
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.monomial_sub, ← hab, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.monomial_single_one]

variable {φ : K₀ →ₐ[k] K}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.toricChartComap (hφ : Function.Injective φ) {p : ℕ} {A₀ : Subalgebra k K₀} {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p (A₀.map φ) Q e α)
    (e₀ : Fin r → K₀ˣ) (he : ∀ i, φ (e₀ i) = e i) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A₀ Q e₀ α :=
  let ψ := Subalgebra.equivMapOfInjective A₀ φ hφ
  let σ₀ : T.S →+* K₀ := A₀.val.toRingHom.comp (ψ.symm.toRingEquiv.toRingHom.comp
    (T.σ.codRestrict (A₀.map φ) (fun x => by
      have : T.σ x ∈ Set.range T.σ := ⟨x, rfl⟩
      rw [T.range] at this; exact this)))
  have hσ : ∀ x, φ (σ₀ x) = T.σ x := fun x => by
    change ((ψ (ψ.symm _) : A₀.map φ) : K) = _
    rw [ψ.apply_symm_apply]; rfl
  have hinj : ∀ x y, φ x = φ y → x = y := fun x y h => hφ h
  { toric := T.toric
    αint := T.αint
    c := T.c
    y := fun i => σ₀ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q T.c) T.S (MvPolynomial.X i))
    S := T.S
    σ := σ₀
    G := T.G
    range := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩; exact (ψ.symm _).2
      · intro hx
        have : φ x ∈ Set.range T.σ := by rw [T.range]; exact ⟨x, hx, rfl⟩
        obtain ⟨s, hs⟩ := this
        exact ⟨s, hinj _ _ (by rw [hσ, hs])⟩
    σconst := fun a => hinj _ _ (by rw [hσ, T.σconst, AlgHom.commutes])
    σmono := fun q => hinj _ _ (by rw [hσ, T.σmono, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.map_monomial φ e₀ e he])
    σy := fun i => rfl
    ker := by
      rw [← T.ker]
      ext x
      simp only [RingHom.mem_ker]
      rw [← hσ x, map_eq_zero_iff φ hφ]
    Gint := T.Gint }

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.ChartComap
