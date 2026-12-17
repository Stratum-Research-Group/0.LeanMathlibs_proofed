import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsomorphismInvariance
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.PiecewiseLinearCharts
universe u

section

section

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.support_cone_at_one_eq_empty (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (hB : B.IsAdmissible) : (B.cone (B.locate 1).1).support = ∅ := by
  obtain ⟨-, hlc, -, -, -, hloc, -, -⟩ := hB
  obtain ⟨hs, -, hpos, hval⟩ := hloc 1
  set s := (B.locate 1).1
  set t := (B.locate 1).2
  set A := (B.cone s).support
  by_contra hne
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨hok, hΛ⟩ := hlc s hs
  let Φ : (ℕ → ℤ) →+ ℚ :=
    { toFun := fun l => ∑ i ∈ A, ((l i : ℤ) : ℚ) * t i
      map_zero' := by simp
      map_add' := by intro a b; simp [add_mul, Finset.sum_add_distrib] }
  have hker : (B.cone s).lattice ≤ Φ.ker := by
    rw [hΛ, AddSubgroup.closure_le]
    rintro l ⟨m, rfl⟩
    have h := hval m
    simp only [MonoidHom.one_apply, toAdd_one, Nat.cast_zero] at h
    show Φ _ = 0
    exact h.symm
  obtain ⟨n, hn, hmem⟩ := hok.2 (Pi.single j 1) (by
    intro i hi
    have : i ≠ j := fun h => hi (h ▸ hj)
    simp [this])
  have h0 : Φ (n • Pi.single j 1) = 0 := hker hmem
  rw [map_nsmul] at h0
  have h1 : Φ (Pi.single j 1) = t j := by
    show ∑ i ∈ A, (((Pi.single j (1 : ℤ) : ℕ → ℤ) i : ℤ) : ℚ) * t i = t j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd hj h
  rw [h1] at h0
  have := hpos j hj
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [nsmul_eq_mul] at h0
  nlinarith [mul_pos hn' this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction_one (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) (hB : B.IsAdmissible) (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.atlasCones B) ψ) (N D : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction B ψ N D 1 = 0 := by
  have hA := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.support_cone_at_one_eq_empty B hB
  obtain ⟨-, -, -, -, -, hloc, -, -⟩ := hB
  obtain ⟨hs, ⟨-, hP⟩, -, -⟩ := hloc 1
  have ht : (B.locate 1).2 = 0 := by
    funext j
    exact hP.1 j (by rw [hA]; exact Finset.notMem_empty j)
  obtain ⟨-, -, F, hF, hinf, -⟩ := hψ _ ⟨_, hs, rfl⟩
  have hψ0 : ψ (B.cone (B.locate 1).1) (B.locate 1).2 = 0 := by
    rw [hinf _ hP]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, hA]
  have hβ : B.correction N 1 = 0 := by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.correction, hA]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction, hψ0, hβ]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.holdsEventuallyForMultiples_and {P Q : ℕ → ℕ → Prop} (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.HoldsEventuallyForMultiples P) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.HoldsEventuallyForMultiples Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.HoldsEventuallyForMultiples fun N D => P N D ∧ Q N D := by
  obtain ⟨N₁, D₁, hD₁, h₁⟩ := hP
  obtain ⟨N₂, D₂, hD₂, h₂⟩ := hQ
  refine ⟨max N₁ N₂, D₁ * D₂, Nat.mul_pos hD₁ hD₂, fun N hN j hj => ⟨?_, ?_⟩⟩
  · have := h₁ N (le_of_max_le_left hN) (j * D₂) (Nat.mul_pos hj hD₂)
    rwa [show j * D₂ * D₁ = j * (D₁ * D₂) by ring] at this
  · have := h₂ N (le_of_max_le_right hN) (j * D₁) (Nat.mul_pos hj hD₁)
    rwa [show j * D₁ * D₂ = j * (D₁ * D₂) by ring] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.eventually_admissible_of_gluing_datum (hPL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallyPiecewiseLinearMinimum.{u}) (hFG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallyFinitelyGeneratedPositiveLocus.{u}) (hCh : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallySaturatedFreeCharts.{u}) (M : Type u) [CommMonoid M]
    (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsGluingDatum M B ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.HoldsEventuallyForMultiples fun N D => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsAdmissibleOrderFunction M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction B ψ N D) := by
  obtain ⟨N₀, D₀, hD, hh⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.holdsEventuallyForMultiples_and (hPL M B ψ h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.holdsEventuallyForMultiples_and (hFG M B ψ h) (hCh M B ψ h))
  exact ⟨N₀, D₀, hD, fun N hN j hj => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction_one B ψ h.2.1.1 h.2.2.2 N _, hh N hN j hj⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction_congr {M M' : Type u} [CommMonoid M] [CommMonoid M'] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (B' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M')
    (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) (N D : ℕ) (u : M →* Multiplicative ℕ) (u' : M' →* Multiplicative ℕ)
    (h1 : (B.locate u).2 = (B'.locate u').2) (h2 : B.cone (B.locate u).1 = B'.cone (B'.locate u').1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction B ψ N D u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction B' ψ N D u' := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.correction
  rw [h1, h2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.exists_uniform_admissible_bounds (Bary : ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (hBary : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsNaturalBarycentricAtlas Bary) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u})
    (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.conesOfType Bary T) ψ) (hPL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallyPiecewiseLinearMinimum.{u}) (hFG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallyFinitelyGeneratedPositiveLocus.{u})
    (hCh : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallySaturatedFreeCharts.{u}) (L : List CommMonCat.{u}) :
    ∃ N₀ D₀ : ℕ, 0 < D₀ ∧ ∀ P ∈ L, ∀ (M : Type u) [CommMonoid M], T M → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → Nonempty (M ≃* P) →
      ∀ N, N₀ ≤ N → ∀ j : ℕ, 0 < j → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsAdmissibleOrderFunction M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction (Bary M) ψ N (j * D₀)) := by
  induction L with
  | nil => exact ⟨0, 1, one_pos, fun P hP => by simp at hP⟩
  | cons P₀ L ih =>
    obtain ⟨N₁, D₁, hD₁, h₁⟩ := ih
    by_cases hrep : ∃ (M₀ : Type u) (_ : CommMonoid M₀), T M₀ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M₀ ∧ Nonempty (M₀ ≃* P₀)
    · obtain ⟨M₀, inst₀, hT₀, hTor₀, ⟨e₀⟩⟩ := hrep
      have hHyp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsGluingDatum M₀ (Bary M₀) ψ := by
        refine ⟨hTor₀, (hBary.1 M₀ hTor₀).1, (hBary.1 M₀ hTor₀).2, fun c hc => hψ c ?_⟩
        obtain ⟨s, hs, rfl⟩ := hc
        exact ⟨M₀, inst₀, hT₀, hTor₀, s, hs, rfl⟩
      obtain ⟨N₂, D₂, hD₂, h₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.eventually_admissible_of_gluing_datum hPL hFG hCh M₀ (Bary M₀) ψ hHyp
      refine ⟨max N₁ N₂, D₁ * D₂, Nat.mul_pos hD₁ hD₂, ?_⟩
      intro P hP M _ hTM hTor ⟨e⟩ N hN j hj
      rcases List.mem_cons.1 hP with rfl | hP
      · have hM₀ := h₂ N (le_of_max_le_right hN) (j * D₁) (Nat.mul_pos hj hD₁)
        rw [show j * D₁ * D₂ = j * (D₁ * D₂) by ring] at hM₀
        have hiso := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.admissibleOrderFunction_iso_invariant M₀ M (e₀.trans e.symm) _ hM₀
        have hfun : (fun u' : M →* Multiplicative ℕ =>
            _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction (Bary M₀) ψ N (j * (D₁ * D₂)) (u'.comp (e₀.trans e.symm).toMonoidHom)) =
            _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction (Bary M) ψ N (j * (D₁ * D₂)) := by
          funext u'
          have hn := hBary.2.1 M₀ M hTor₀ hTor (e₀.trans e.symm) u'
          exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction_congr _ _ ψ N _ _ _ hn.1 hn.2).symm
        rw [hfun] at hiso
        exact hiso
      · have := h₁ P hP M hTM hTor ⟨e⟩ N (le_of_max_le_left hN) (j * D₂) (Nat.mul_pos hj hD₂)
        rwa [show j * D₂ * D₁ = j * (D₁ * D₂) by ring] at this
    · refine ⟨N₁, D₁, hD₁, ?_⟩
      intro P hP M _ hTM hTor ⟨e⟩
      rcases List.mem_cons.1 hP with rfl | hP
      · exact absurd ⟨M, inferInstance, hTM, hTor, ⟨e⟩⟩ hrep
      · exact h₁ P hP M hTM hTor ⟨e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.gluing_of_piecewise_linear_fg_charts (hPL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallyPiecewiseLinearMinimum.{u}) (hFG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallyFinitelyGeneratedPositiveLocus.{u}) (hCh : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallySaturatedFreeCharts.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.AdmissibleGluing.{u} := by
  intro Bary hBary T hT ψ hψ
  obtain ⟨L, hL⟩ := hT
  obtain ⟨N₀, D₀, -, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.exists_uniform_admissible_bounds Bary hBary T ψ hψ hPL hFG hCh L
  refine ⟨N₀, D₀, ?_⟩
  intro M _ hTM hTor
  obtain ⟨P, hP, ⟨e⟩⟩ := hL M hTM
  have := h P hP M hTM hTor ⟨e⟩ N₀ le_rfl 1 one_pos
  rw [one_mul] at this
  exact this

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.PiecewiseLinearCharts
