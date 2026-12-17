import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.Coordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.FullChains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.LinearBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.PiecewiseLinearData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.RationalEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.DifferencesOfEvaluations
universe u

section

open Filter

variable {M : Type u} [CommMonoid M]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations (f : (M →* Multiplicative ℕ) → ℚ) : Prop := ∃ p : M × M, ∀ w, f w = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w p.1 - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w p.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_map_mul (w : M →* Multiplicative ℕ) (a b : M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w (a * b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w a + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w b := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat, map_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_map_pow (w : M →* Multiplicative ℕ) (a : M) (n : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w (a ^ n) = n * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w a := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations.add {f g : (M →* Multiplicative ℕ) → ℚ} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations f) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations (fun w => f w + g w) := by
  obtain ⟨⟨a, b⟩, hf⟩ := hf
  obtain ⟨⟨c, d⟩, hg⟩ := hg
  exact ⟨(a * c, b * d), fun w => by simp only [hf w, hg w, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_map_mul]; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations.zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations (M := M) (fun _ => (0 : ℚ)) := ⟨(1, 1), fun w => by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations.zmul {f : (M →* Multiplicative ℕ) → ℚ} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations f) (z : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations (fun w => (z : ℚ) * f w) := by
  obtain ⟨⟨a, b⟩, hf⟩ := hf
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · exact ⟨(a ^ n, b ^ n), fun w => by simp only [hf w, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_map_pow]; push_cast; ring⟩
  · exact ⟨(b ^ n, a ^ n), fun w => by simp only [hf w, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_map_pow]; push_cast; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations.sum {ι : Type*} (S : Finset ι) (f : ι → (M →* Multiplicative ℕ) → ℚ) (h : ∀ i ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations (f i)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations (fun w => ∑ i ∈ S, f i w) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations.zero
  | insert a S ha ih =>
    have := (h a (Finset.mem_insert_self a S)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    simpa [Finset.sum_insert ha] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_eq_sub_of_mem_closure (E : M →* Multiplicative (ℕ → ℤ)) {l : ℕ → ℤ}
    (hl : l ∈ AddSubgroup.closure (Set.range fun m => Multiplicative.toAdd (E m))) :
    ∃ a b : M, l = Multiplicative.toAdd (E a) - Multiplicative.toAdd (E b) := by
  induction hl using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨m, rfl⟩ := hx; exact ⟨m, 1, by simp⟩
  | zero => exact ⟨1, 1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a * c, b * d, by simp only [map_mul, toAdd_mul]; abel⟩
  | neg x _ hx => obtain ⟨a, b, rfl⟩ := hx; exact ⟨b, a, by simp⟩

variable {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} {ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ} {F : Finset (Submonoid M) → Finset (ℕ → ℚ)}
  {R : Finset (Submonoid M) → (ℕ → ℚ) → Finset (ℕ → ℚ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_integral_multiple_coordinate (hB : B.IsAdmissible) {s : Finset (Submonoid M)} (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) {j : ℕ} (hj : j ∈ (B.cone s).support) :
    ∃ n : ℕ, 0 < n ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations (fun w => (n : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w j) := by
  obtain ⟨-, hlc, -⟩ := hB
  obtain ⟨hok, hΛ⟩ := hlc s hs.1
  obtain ⟨n, hn, hmem⟩ := hok.2 (Pi.single j 1) (fun i hi => by
    have : i ≠ j := fun e => hi (e ▸ hj)
    simp [this])
  rw [hΛ] at hmem
  obtain ⟨a, b, hab⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_eq_sub_of_mem_closure (B.evaluation s) hmem
  have hi : ∀ i, B.rationalEvaluation s a i - B.rationalEvaluation s b i = (((n • Pi.single j (1 : ℤ) : ℕ → ℤ) i : ℤ) : ℚ) := by
    intro i; rw [hab]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.rationalEvaluation]
  refine ⟨n, hn, (a, b), fun w => ?_⟩
  obtain ⟨-, hcw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_spec hs w
  rw [hcw a, hcw b]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, hi]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro h; exact absurd hj h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_common_denominator (hB : B.IsAdmissible) :
    ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ N k : ℕ, ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s → ∀ l ∈ F s,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations (fun w => ((k * D₀ : ℕ) : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l w) := by
  classical
  have hfin := hB.1
  have hn : ∀ (s : Finset (Submonoid M)) (j : ℕ), ∃ n : ℕ, 0 < n ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s → j ∈ (B.cone s).support → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations (fun w => (n : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w j)) := by
    intro s j
    by_cases h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s ∧ j ∈ (B.cone s).support
    · obtain ⟨n, hn, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_integral_multiple_coordinate hB h.1 h.2; exact ⟨n, hn, fun _ _ => hI⟩
    · exact ⟨1, one_pos, fun a b => absurd ⟨a, b⟩ h⟩
  choose nn hnn using hn
  set S := hfin.toFinset
  set P1 := ∏ s ∈ S, ∏ j ∈ (B.cone s).support, nn s j
  set P2 := ∏ s ∈ S, ∏ l ∈ F s, ∏ j ∈ (B.cone s).support, (l j).den
  refine ⟨P1 * P2, Nat.mul_pos (Finset.prod_pos fun s _ => Finset.prod_pos fun j _ => (hnn s j).1)
    (Finset.prod_pos fun s _ => Finset.prod_pos fun l _ => Finset.prod_pos fun j _ => (l j).den_pos), ?_⟩
  intro N k s hs l hl
  have hsS : s ∈ S := hfin.mem_toFinset.2 hs.1
  have hz : ∀ j ∈ (B.cone s).support, ∃ z : ℤ, (z : ℚ) * nn s j = ((k * (P1 * P2) : ℕ) : ℚ) * (l j + (N : ℚ) ^ j) := by
    intro j hj
    have h1 : nn s j ∣ P1 := (Finset.dvd_prod_of_mem (nn s) hj).trans
      (Finset.dvd_prod_of_mem (fun s => ∏ j ∈ (B.cone s).support, nn s j) hsS)
    have h2 : (l j).den ∣ P2 := ((Finset.dvd_prod_of_mem (fun j => (l j).den) hj).trans
      (Finset.dvd_prod_of_mem (fun l => ∏ j ∈ (B.cone s).support, (l j).den) hl)).trans
      (Finset.dvd_prod_of_mem (fun s => ∏ l ∈ F s, ∏ j ∈ (B.cone s).support, (l j).den) hsS)
    obtain ⟨q, hq⟩ := mul_dvd_mul h1 h2
    refine ⟨k * q * ((l j).num + (l j).den * N ^ j), ?_⟩
    rw [hq]
    have hnum : ((l j).num : ℚ) = l j * (l j).den := (Rat.mul_den_eq_num (l j)).symm
    push_cast
    rw [hnum]
    ring
  choose! z hz using hz
  have hform : ∀ w, ((k * (P1 * P2) : ℕ) : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l w =
      ∑ j ∈ (B.cone s).support, (z j : ℚ) * ((nn s j : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w j) := by
    intro w
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    rw [show (z j : ℚ) * ((nn s j : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w j) = ((z j : ℚ) * nn s j) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w j by ring, hz j hj]
    beta_reduce; ring
  obtain ⟨p, hp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsDifferenceOfEvaluations.sum (B.cone s).support (fun j w => (z j : ℚ) * ((nn s j : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w j))
    (fun j hj => ((hnn s j).2 hs hj).zmul (z j))
  exact ⟨p, fun w => by show _ * _ = _; rw [hform w]; exact hp w⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight_nonneg (hB : B.IsAdmissible) (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.atlasCones B) ψ) (N : ℕ) (u : M →* Multiplicative ℕ) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N u := by
  obtain ⟨-, -, -, -, -, hloc, -, -⟩ := hB
  obtain ⟨hs, ⟨-, hP⟩, -, -⟩ := hloc u
  have h1 := (hψ _ ⟨_, hs, rfl⟩).2.1 _ hP
  have h2 : 0 ≤ B.correction N u :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hP.2 j))
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight; linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.piecewise_linearity : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallyPiecewiseLinearMinimum.{u} := by
  intro M _ B ψ hH
  classical
  obtain ⟨-, hB, hProj, hψ⟩ := hH
  obtain ⟨F, R, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_isPiecewiseLinearData hψ
  obtain ⟨v, hgen⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_generic_valuation hB.1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eventually_totalHeight_le_all_linearBounds hB hProj hψ hD)
  obtain ⟨D₀, hD₀, hint⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_common_denominator (F := F) hB.1
  refine ⟨N₁, D₀, hD₀, fun N hN k _ => ?_⟩
  have hfin := hB.1.1
  have hpr : ∀ q : Finset (Submonoid M) × (ℕ → ℚ), ∃ p : M × M, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B q.1 ∧ q.2 ∈ F q.1) →
      ∀ w, ((k * D₀ : ℕ) : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N q.1 q.2 w = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w p.1 - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w p.2 := by
    intro q
    by_cases h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B q.1 ∧ q.2 ∈ F q.1
    · obtain ⟨p, hp⟩ := hint N k q.1 h.1 q.2 h.2; exact ⟨p, fun _ => hp⟩
    · exact ⟨(1, 1), fun h' => absurd h' h⟩
  choose pr hpr using hpr
  set FP := (hfin.toFinset.filter (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B)).biUnion (fun s => (F s).image (fun l => (s, l)))
  have hFP : ∀ q ∈ FP, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B q.1 ∧ q.2 ∈ F q.1 := by
    intro q hq
    obtain ⟨s, hs, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨(Finset.mem_filter.1 hs).2, hl⟩
  have hFP' : ∀ s l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s → l ∈ F s → (s, l) ∈ FP := fun s l hs hl =>
    Finset.mem_biUnion.2 ⟨s, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hs.1, hs⟩, Finset.mem_image.2 ⟨l, hl, rfl⟩⟩
  have hval : ∀ u, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction B ψ N (k * D₀) u : ℕ) : ℚ) = ((k * D₀ : ℕ) : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N u := by
    intro u
    obtain ⟨s, l, x, hs, hl, hx, hxu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_piece_attaining hB hD hgen u
    have hGL := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight_eq_linearBound hB hψ hD hs hl hx hxu N
    have hp := hpr (s, l) ⟨hs, hl⟩ u
    dsimp only at hp
    set z : ℤ := ((Multiplicative.toAdd (u (pr (s, l)).1) : ℕ) : ℤ) -
      ((Multiplicative.toAdd (u (pr (s, l)).2) : ℕ) : ℤ)
    have hz : ((k * D₀ : ℕ) : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N u = z := by rw [hGL, hp]; simp [z, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat]
    have hz0 : 0 ≤ z := by
      have : (0 : ℚ) ≤ z := by rw [← hz]; exact mul_nonneg (Nat.cast_nonneg _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight_nonneg hB.1 hψ N u)
      exact_mod_cast this
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.piecewiseFunction_eq_mul, hz, Int.floor_intCast]
    rw [show ((z.toNat : ℕ) : ℚ) = ((z.toNat : ℤ) : ℚ) by norm_cast, Int.toNat_of_nonneg hz0]
  obtain ⟨s1, l1, -, hs1, hl1, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_piece_attaining hB hD hgen 1
  refine ⟨FP.image pr, ⟨pr (s1, l1), Finset.mem_image_of_mem _ (hFP' s1 l1 hs1 hl1)⟩, fun u => ⟨?_, ?_⟩⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have hle := hN₁ N hN q.1 (hFP q hq).1 q.2 (hFP q hq).2 u
    have hq' : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction B ψ N (k * D₀) u : ℕ) : ℚ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat u (pr q).1 - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat u (pr q).2 := by
      rw [hval u, ← hpr q (hFP q hq) u]
      exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat] at hq'
    exact_mod_cast hq'
  · obtain ⟨s, l, x, hs, hl, hx, hxu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_piece_attaining hB hD hgen u
    refine ⟨pr (s, l), Finset.mem_image_of_mem _ (hFP' s l hs hl), ?_⟩
    have hp := hpr (s, l) ⟨hs, hl⟩ u
    dsimp only at hp
    have hq' : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction B ψ N (k * D₀) u : ℕ) : ℚ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat u (pr (s, l)).1 - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat u (pr (s, l)).2 := by
      rw [hval u, ← hp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight_eq_linearBound hB hψ hD hs hl hx hxu N]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat] at hq'
    exact_mod_cast hq'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.DifferencesOfEvaluations
