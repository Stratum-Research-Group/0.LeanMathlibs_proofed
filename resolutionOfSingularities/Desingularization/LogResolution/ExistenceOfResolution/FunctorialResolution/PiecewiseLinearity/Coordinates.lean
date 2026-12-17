import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.FullChains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.PiecewiseLinearData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.RationalEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.Coordinates
universe u

section

open Polynomial Filter

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eventually_le_polynomial_sum (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) (d : ℕ → ℚ) (j0 : ℕ) (hj0 : j0 ∈ J) (hd : d j0 ≠ 0)
    (hpos : ∀ᶠ N : ℕ in atTop, 0 ≤ ∑ j ∈ J, (N : ℚ) ^ j * d j) (C0 : ℚ) :
    ∀ᶠ N : ℕ in atTop, C0 ≤ ∑ j ∈ J, (N : ℚ) ^ j * d j := by
  let Q : ℚ[X] := ∑ j ∈ J, Polynomial.C (d j) * X ^ j
  have hev : ∀ q : ℚ, Q.eval q = ∑ j ∈ J, q ^ j * d j := by
    intro q
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hQ0 : Q ≠ 0 := by
    intro h
    have hc := congrArg (fun p => p.coeff j0) h
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single j0 (fun j _ hj => if_neg (Ne.symm hj)) (fun h => absurd hj0 h), if_pos rfl] at hc
    exact hd hc
  have hroot : Q.IsRoot 0 := by
    rw [Polynomial.IsRoot, hev]
    apply Finset.sum_eq_zero
    intro j hj
    have := hJ j hj
    rw [zero_pow (by omega), zero_mul]
  have hdeg : 0 < Q.degree := Polynomial.degree_pos_of_root hQ0 hroot
  have hcast := tendsto_natCast_atTop_atTop (R := ℚ)
  by_cases hlc : 0 ≤ Q.leadingCoeff
  · have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := Q) hdeg hlc).comp hcast
    filter_upwards [ht.eventually_ge_atTop C0] with N hN
    have h2 : C0 ≤ Q.eval (N : ℚ) := hN
    rwa [hev] at h2
  · push Not at hlc
    have ht := (Polynomial.tendsto_atBot_of_leadingCoeff_nonpos (P := Q) hdeg hlc.le).comp hcast
    have h2 := ht.eventually_lt_atBot 0
    exfalso
    obtain ⟨N, hN1, hN2⟩ := (hpos.and h2).exists
    have h3 : Q.eval (N : ℚ) < 0 := hN2
    rw [hev] at h3
    linarith

variable {M : Type u} [CommMonoid M]

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (s : Finset (Submonoid M)) (w : M →* Multiplicative ℕ) : ℕ → ℚ :=
  if h : ∃ x : ℕ → ℚ, (∀ j ∉ (B.cone s).support, x j = 0) ∧ ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) x then h.choose
  else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_spec {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} {s : Finset (Submonoid M)} (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) (w : M →* Multiplicative ℕ) :
    (∀ j ∉ (B.cone s).support, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w j = 0) ∧ ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w) := by
  have h := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_mem_range_iff B s w).1 (hs.2 w)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates, dif_pos h]
  exact h.choose_spec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_eq {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : B.IsAdmissible) {s : Finset (Submonoid M)} (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) {w : M →* Multiplicative ℕ}
    {x : ℕ → ℚ} (hx0 : ∀ j ∉ (B.cone s).support, x j = 0) (hx : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w = x :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_unique hB hs.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_spec hs w).1 hx0 (fun m => by rw [← (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_spec hs w).2 m, ← hx m])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (N : ℕ) (s : Finset (Submonoid M)) (l : ℕ → ℚ) (w : M →* Multiplicative ℕ) : ℚ :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w) + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (fun j => (N : ℚ) ^ j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) (N : ℕ) (w : M →* Multiplicative ℕ) : ℚ :=
  ψ (B.cone (B.locate w).1) (B.locate w).2 + B.correction N w

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.piecewiseFunction_eq_mul (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) (N D : ℕ) (w : M →* Multiplicative ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N D w = D * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N w := rfl

variable {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} {ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ} {F : Finset (Submonoid M) → Finset (ℕ → ℚ)}
  {R : Finset (Submonoid M) → (ℕ → ℚ) → Finset (ℕ → ℚ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight_eq_linearBound (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.atlasCones B) ψ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsPiecewiseLinearData B ψ F R) {s : Finset (Submonoid M)}
    (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) {l : ℕ → ℚ} (hl : l ∈ F s) {x : ℕ → ℚ} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R s l)) {w : M →* Multiplicative ℕ}
    (hw : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) x) (N : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N w = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l w := by
  have hxP : x ∈ (B.cone s).positiveOrthant ∧ ψ (B.cone s) x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l x := by
    rw [← ((hD s hs.1).2.2.2 l hl).2] at hx
    exact hx
  have hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w = x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_eq hB.1 hs hxP.1.1 hw
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound
  rw [hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.piecewiseFunction_location_eq hB hψ hs.1 hxP.1 hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.heightFunction_eq_sum hB hs.1 hxP.1 hw N, hxP.2]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eventually_totalHeight_le_linearBound (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) (hProj : B.IsProjective) (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.atlasCones B) ψ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsPiecewiseLinearData B ψ F R)
    {s : Finset (Submonoid M)} (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) {l : ℕ → ℚ} (hl : l ∈ F s) (w : M →* Multiplicative ℕ) :
    ∀ᶠ N : ℕ in atTop, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N w ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l w := by
  classical
  obtain ⟨N₀, hN₀⟩ := hProj
  obtain ⟨-, -, -, -, hlab, hloc, -, -⟩ := hB.1
  obtain ⟨hx0, hxw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_spec hs w
  have ht0 : ∀ j ∉ (B.cone (B.locate w).1).support, (B.locate w).2 j = 0 := (hloc w).2.1.2.1
  set x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w
  set sw := (B.locate w).1
  set t := (B.locate w).2
  set J := (B.cone s).support ∪ (B.cone sw).support
  have hbeta : ∀ N : ℕ, B.correction N w = ∑ j ∈ J, (N : ℚ) ^ j * t j := by
    intro N
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.correction
    apply Finset.sum_subset Finset.subset_union_right
    intro j _ hj
    have := ht0 j hj
    simp only [t, sw] at this
    rw [this, mul_zero]
  have hsx : ∀ N : ℕ, ∑ j ∈ (B.cone s).support, (N : ℚ) ^ j * x j = ∑ j ∈ J, (N : ℚ) ^ j * x j := by
    intro N
    apply Finset.sum_subset Finset.subset_union_left
    intro j _ hj
    simp [hx0 j hj]
  have hlinx : ∀ N : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (fun j => (N : ℚ) ^ j) x = ∑ j ∈ (B.cone s).support, (N : ℚ) ^ j * x j :=
    fun N => rfl
  have hdiff : ∀ N : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l w - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N w =
      ∑ j ∈ J, (N : ℚ) ^ j * (x j - t j) - (ψ (B.cone sw) t - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l x) := by
    intro N
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight
    rw [hbeta, hlinx, hsx]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hnn : ∀ N : ℕ, N₀ ≤ N → 0 ≤ ∑ j ∈ J, (N : ℚ) ^ j * (x j - t j) := by
    intro N hN
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.heightFunction_le_sum hB.1 (fun u v => (hN₀ N hN u v).1) hs.1 hx0 hxw
    rw [hbeta N, hsx N] at h1
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  by_cases hall : ∀ j ∈ J, x j = t j
  · have hxt : x = t := by
      funext j
      by_cases hj : j ∈ J
      · exact hall j hj
      · rw [Finset.mem_union, not_or] at hj
        rw [hx0 j hj.1, ht0 j hj.2]
    have hxP : x ∈ (B.cone s).positiveOrthant := ⟨hx0, fun j => by rw [hxt]; exact (hloc w).2.1.2.2 j⟩
    have hψ' : ψ (B.cone sw) t = ψ (B.cone s) x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.piecewiseFunction_location_eq hB hψ hs.1 hxP hxw
    have hle := (hD s hs.1).2.1 x hxP l hl
    filter_upwards with N
    have h1 := hdiff N
    have hsum : ∑ j ∈ J, (N : ℚ) ^ j * (x j - t j) = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [hall j hj, sub_self, mul_zero])
    linarith
  · push Not at hall
    obtain ⟨j0, hj0, hne⟩ := hall
    have hJ : ∀ j ∈ J, 1 ≤ j := by
      intro j hj
      rcases Finset.mem_union.1 hj with h | h
      · exact hlab s hs.1 j h
      · exact hlab sw (hloc w).1 j h
    have hev := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eventually_le_polynomial_sum J hJ (fun j => x j - t j) j0 hj0 (sub_ne_zero.2 hne)
      (eventually_atTop.2 ⟨N₀, hnn⟩) (ψ (B.cone sw) t - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l x)
    filter_upwards [hev] with N hN
    have h1 := hdiff N
    linarith

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.Coordinates
