import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.RationalEvaluation
universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat {M : Type u} [CommMonoid M] (w : M →* Multiplicative ℕ) (m : M) : ℚ :=
  ((Multiplicative.toAdd (w m) : ℕ) : ℚ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_mul {M : Type u} [CommMonoid M] (w w' : M →* Multiplicative ℕ) (m : M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (w * w') m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w' m := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_pow {M : Type u} [CommMonoid M] (w : M →* Multiplicative ℕ) (k : ℕ) (m : M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (w ^ k) m = k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_one {M : Type u} [CommMonoid M] (m : M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (1 : M →* Multiplicative ℕ) m = 0 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_add (A : Finset ℕ) (l x y : ℕ → ℚ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l (x + y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l x + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l y := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, mul_add, Finset.sum_add_distrib]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_sub (A : Finset ℕ) (l x y : ℕ → ℚ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l (x - y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l x - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l y := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, mul_sub, Finset.sum_sub_distrib]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_smul (A : Finset ℕ) (l x : ℕ → ℚ) (c : ℚ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l (c • x) = c * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l x := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_sum (A : Finset ℕ) (l : ℕ → ℚ) {ι : Type*} (R : Finset ι) (a : ι → ℚ) (r : ι → ℕ → ℚ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l (∑ i ∈ R, a i • r i) = ∑ i ∈ R, a i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l (r i) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_mono {A A' : Finset ℕ} (h : A ⊆ A') (l t : ℕ → ℚ) (ht : ∀ j ∉ A, t j = 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A' l t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l t := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm
  symm
  apply Finset.sum_subset h
  intro j _ hj; simp [ht j hj]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_restrictInt (A Bl : Finset ℕ) (hBl : Bl ⊆ A) (l : ℕ → ℤ) (t : ℕ → ℚ) (ht : ∀ j ∉ Bl, t j = 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm Bl (fun j => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict Bl l j : ℤ) : ℚ)) t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (fun j => ((l j : ℤ) : ℚ)) t := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_mono hBl _ t ht]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm
  apply Finset.sum_congr rfl; intro j hj
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict, hj]

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_unique {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : B.IsAdmissible) {s : Finset (Submonoid M)} (hs : s ∈ B.charts) {x y : ℕ → ℚ}
    (hx : ∀ j ∉ (B.cone s).support, x j = 0) (hy : ∀ j ∉ (B.cone s).support, y j = 0)
    (h : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) y) : x = y := by
  obtain ⟨-, hlc, -, -, -, -, -, -⟩ := hB
  obtain ⟨hok, hΛ⟩ := hlc s hs
  set A := (B.cone s).support
  let Φ : (ℕ → ℤ) →+ ℚ :=
    { toFun := fun l => ∑ i ∈ A, ((l i : ℤ) : ℚ) * (x i - y i)
      map_zero' := by simp
      map_add' := by intro a b; simp [add_mul, Finset.sum_add_distrib] }
  have hker : (B.cone s).lattice ≤ Φ.ker := by
    rw [hΛ, AddSubgroup.closure_le]
    rintro l ⟨m, rfl⟩
    have h1 := h m
    show Φ _ = 0
    show ∑ i ∈ A, _ = (0:ℚ)
    have : ∑ i ∈ A, (((Multiplicative.toAdd (B.evaluation s m)) i : ℤ) : ℚ) * (x i - y i)
        = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (B.rationalEvaluation s m) x - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (B.rationalEvaluation s m) y := by
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.rationalEvaluation, mul_sub, Finset.sum_sub_distrib]
    rw [this, h1, sub_self]
  funext j
  by_cases hj : j ∈ A
  · obtain ⟨n, hn, hmem⟩ := hok.2 (Pi.single j 1) (by
      intro i hi
      have : i ≠ j := fun e => hi (e ▸ hj)
      simp [this])
    have h0 : Φ (n • Pi.single j 1) = 0 := hker hmem
    rw [map_nsmul] at h0
    have h1 : Φ (Pi.single j 1) = x j - y j := by
      show ∑ i ∈ A, (((Pi.single j (1 : ℤ) : ℕ → ℤ) i : ℤ) : ℚ) * (x i - y i) = x j - y j
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact absurd hj h
    rw [h1, nsmul_eq_mul] at h0
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have := (mul_eq_zero.1 h0).resolve_left hn'
    linarith
  · rw [hx j hj, hy j hj]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator (Bl : Finset ℕ) : ℕ → ℚ := fun j => if j ∈ Bl then 1 else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_finsetIndicator_int (Bl : Finset ℕ) (l : ℕ → ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm Bl (fun j => ((l j : ℤ) : ℚ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator Bl) = ((∑ j ∈ Bl, l j : ℤ) : ℚ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator; push_cast; apply Finset.sum_congr rfl; intro j hj; simp [hj]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator_mem_lattice_inter_positive (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator c.support ∈ c.dualLattice ∩ c.positiveOrthant := by
  refine ⟨⟨fun j hj => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator, hj], fun l _ => ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_finsetIndicator_int c.support l⟩⟩, fun j hj => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator, hj],
    fun j => by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator; split_ifs <;> norm_num⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.chain_eq_of_same_evaluation {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : B.IsAdmissible) {s1 s2 : Finset (Submonoid M)} (h1 : s1 ∈ B.charts) (h2 : s2 ∈ B.charts)
    (hc : B.cone s1 = B.cone s2) (hev : ∀ m, B.evaluation s1 m = B.evaluation s2 m) : s1 = s2 := by
  obtain ⟨-, -, -, -, -, hloc, huniq, hex⟩ := hB
  obtain ⟨w, hw⟩ := hex s1 h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator (B.cone s1).support) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator_mem_lattice_inter_positive _) (fun j hj => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator, hj])
  obtain ⟨-, -, -, hval⟩ := hloc w
  rw [hw] at hval
  have := huniq w s2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator (B.cone s1).support) h2 (by rw [← hc]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator_mem_lattice_inter_positive _).2)
    (fun j hj => by rw [← hc] at hj; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator, hj])
    (fun m => by
      have he : B.rationalEvaluation s1 m = B.rationalEvaluation s2 m := by funext j; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.rationalEvaluation, hev]
      rw [hval m, ← hc, he])
  rw [hw] at this
  exact (Prod.mk.inj this).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_subchain_face {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) {s : Finset (Submonoid M)} (hs : s ∈ B.charts) {Bl : Finset ℕ}
    (hBl : Bl ⊆ (B.cone s).support) :
    ∃ s' ⊆ s, s' ∈ B.charts ∧ B.cone s' = (B.cone s).face Bl ∧
      ∀ m, Multiplicative.toAdd (B.evaluation s' m) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict Bl (Multiplicative.toAdd (B.evaluation s m)) := by
  classical
  obtain ⟨hOK, hcard⟩ := hB
  have hsub := hOK.2.2.1
  have key := Finset.surj_on_of_inj_on_of_card_le (s := s.powerset) (t := (B.cone s).support.powerset)
    (fun a _ => (B.cone a).support)
    (by
      intro a ha
      obtain ⟨-, Bl', hBl', hlc', -⟩ := hsub s hs a (Finset.mem_powerset.1 ha)
      rw [Finset.mem_powerset, hlc']; exact hBl')
    (by
      intro a1 a2 ha1 ha2 heq
      obtain ⟨hc1, B1, -, hlc1, hev1⟩ := hsub s hs a1 (Finset.mem_powerset.1 ha1)
      obtain ⟨hc2, B2, -, hlc2, hev2⟩ := hsub s hs a2 (Finset.mem_powerset.1 ha2)
      have hA1 : (B.cone a1).support = B1 := by rw [hlc1]; rfl
      have hA2 : (B.cone a2).support = B2 := by rw [hlc2]; rfl
      have hB12 : B1 = B2 := by rw [← hA1, ← hA2]; exact heq
      subst hB12
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.chain_eq_of_same_evaluation hOK hc1 hc2 (by rw [hlc1, hlc2])
        (fun m => by apply Multiplicative.toAdd.injective; rw [hev1, hev2]))
    (by simp [Finset.card_powerset, hcard s hs])
  obtain ⟨a, ha, hb⟩ := key Bl (Finset.mem_powerset.2 hBl)
  obtain ⟨hc, Bl', -, hlc', hev'⟩ := hsub s hs a (Finset.mem_powerset.1 ha)
  have : Bl' = Bl := by rw [hb, hlc']; rfl
  subst this
  exact ⟨a, Finset.mem_powerset.1 ha, hc, hlc', hev'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eq_zero_off_support_filter (A : Finset ℕ) (t : ℕ → ℚ) (ht : ∀ j ∉ A, t j = 0) :
    ∀ j ∉ A.filter (fun j => t j ≠ 0), t j = 0 := by
  intro j hj; by_contra hne
  exact hj (Finset.mem_filter.2 ⟨by by_contra hA; exact hne (ht j hA), hne⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.location_of_mem_positive {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) {s : Finset (Submonoid M)} (hs : s ∈ B.charts) {t : ℕ → ℚ}
    (ht : t ∈ (B.cone s).positiveOrthant) {w : M →* Multiplicative ℕ} (hw : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) t) :
    ∃ s' ⊆ s, B.locate w = (s', t) ∧ B.cone s' = (B.cone s).face ((B.cone s).support.filter (fun j => t j ≠ 0)) := by
  classical
  obtain ⟨s', hs's, hs', hlc', hev'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_subchain_face hB hs (Finset.filter_subset (fun j => t j ≠ 0) (B.cone s).support)
  refine ⟨s', hs's, ?_, hlc'⟩
  have htB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eq_zero_off_support_filter _ t ht.1
  obtain ⟨-, -, -, -, -, -, huniq, -⟩ := hB.1
  apply huniq w s' t hs'
  · rw [hlc']; exact ⟨htB, ht.2⟩
  · intro j hj
    rw [hlc'] at hj
    have := (Finset.mem_filter.1 hj).2
    exact lt_of_le_of_ne (ht.2 j) (Ne.symm this)
  · intro m
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _
    rw [hw m, hlc']
    show _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm ((B.cone s).support.filter (fun j => t j ≠ 0)) (fun j => ((Multiplicative.toAdd (B.evaluation s' m) j : ℤ) : ℚ)) t
    rw [hev', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_restrictInt _ _ (Finset.filter_subset _ _) _ t htB]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.piecewiseFunction_location_eq {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) {ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ} (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.atlasCones B) ψ)
    {s : Finset (Submonoid M)} (hs : s ∈ B.charts) {t : ℕ → ℚ}
    (ht : t ∈ (B.cone s).positiveOrthant) {w : M →* Multiplicative ℕ} (hw : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) t) :
    ψ (B.cone (B.locate w).1) (B.locate w).2 = ψ (B.cone s) t := by
  classical
  obtain ⟨s', -, hloc, hlc'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.location_of_mem_positive hB hs ht hw
  rw [hloc]
  show ψ (B.cone s') t = _
  rw [hlc']
  exact (hψ (B.cone s) ⟨s, hs, rfl⟩).1 _ (Finset.filter_subset _ _) t (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eq_zero_off_support_filter _ t ht.1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.heightFunction_eq_sum {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) {s : Finset (Submonoid M)} (hs : s ∈ B.charts) {t : ℕ → ℚ}
    (ht : t ∈ (B.cone s).positiveOrthant) {w : M →* Multiplicative ℕ} (hw : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) t)
    (N : ℕ) : B.correction N w = ∑ j ∈ (B.cone s).support, (N : ℚ) ^ j * t j := by
  classical
  obtain ⟨s', -, hloc, hlc'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.location_of_mem_positive hB hs ht hw
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.correction
  rw [hloc]
  show ∑ j ∈ (B.cone s').support, (N : ℚ) ^ j * t j = _
  rw [hlc']
  show ∑ j ∈ (B.cone s).support.filter (fun j => t j ≠ 0), (N : ℚ) ^ j * t j = _
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j _ hj; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eq_zero_off_support_filter _ t ht.1 j hj]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_lattice_point_valuation {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) {s : Finset (Submonoid M)} (hs : s ∈ B.charts) {t : ℕ → ℚ}
    (htL : t ∈ (B.cone s).dualLattice) (htP : t ∈ (B.cone s).positiveOrthant) :
    ∃ w : M →* Multiplicative ℕ, ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) t := by
  classical
  set Bl := (B.cone s).support.filter (fun j => t j ≠ 0)
  obtain ⟨s', -, hs', hlc', hev'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_subchain_face hB hs (Finset.filter_subset (fun j => t j ≠ 0) (B.cone s).support)
  have htB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eq_zero_off_support_filter _ t htP.1
  obtain ⟨-, -, -, -, -, hloc, -, hex⟩ := hB.1
  obtain ⟨w, hw⟩ := hex s' hs' t (by
      rw [hlc']
      refine ⟨⟨htB, ?_⟩, htB, htP.2⟩
      intro l hl
      obtain ⟨l0, hl0, rfl⟩ := AddSubgroup.mem_map.1 hl
      rw [show ((B.cone s).face Bl).support = Bl from rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_restrictInt _ _ (Finset.filter_subset _ _) _ t htB]
      exact htL.2 l0 hl0)
    (by
      intro j hj
      rw [hlc'] at hj
      exact lt_of_le_of_ne (htP.2 j) (Ne.symm (Finset.mem_filter.1 hj).2))
  refine ⟨w, fun m => ?_⟩
  obtain ⟨-, -, -, hval⟩ := hloc w
  rw [hw] at hval
  show ((Multiplicative.toAdd (w m) : ℕ) : ℚ) = _
  rw [hval m]
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s').support (B.rationalEvaluation s' m) t = _
  rw [hlc']
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm Bl (fun j => ((Multiplicative.toAdd (B.evaluation s' m) j : ℤ) : ℚ)) t = _
  rw [hev', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_restrictInt _ _ (Finset.filter_subset _ _) _ t htB]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_interior_point {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : B.IsAdmissible) {s : Finset (Submonoid M)} (hs : s ∈ B.charts) :
    ∃ v : M →* Multiplicative ℕ, B.locate v = (s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator (B.cone s).support) ∧
      ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat v m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator (B.cone s).support) := by
  obtain ⟨-, -, -, -, -, hloc, -, hex⟩ := hB
  obtain ⟨v, hv⟩ := hex s hs _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator_mem_lattice_inter_positive _) (fun j hj => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator, hj])
  refine ⟨v, hv, fun m => ?_⟩
  obtain ⟨-, -, -, hval⟩ := hloc v
  rw [hv] at hval
  exact hval m

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.location_shift {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : B.IsAdmissible) {s : Finset (Submonoid M)} (hs : s ∈ B.charts) {x : ℕ → ℚ}
    (hx0 : ∀ j ∉ (B.cone s).support, x j = 0) {w : M →* Multiplicative ℕ}
    (hx : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) x) {v : M →* Multiplicative ℕ}
    (hv : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat v m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator (B.cone s).support)) (k : ℕ)
    (hk : ∀ j ∈ (B.cone s).support, 0 < x j + k) :
    B.locate (w * v ^ k) = (s, x + (k : ℚ) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator (B.cone s).support) := by
  obtain ⟨-, -, -, -, -, -, huniq, -⟩ := hB
  apply huniq _ s _ hs
  · refine ⟨fun j hj => by simp [hx0 j hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator, hj], fun j => ?_⟩
    by_cases hj : j ∈ (B.cone s).support
    · have := hk j hj; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator, hj]; linarith
    · simp [hx0 j hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator, hj]
  · intro j hj; have := hk j hj; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator, hj]; linarith
  · intro m
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (w * v ^ k) m = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_pow, hx m, hv m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_smul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_shift_pos (A : Finset ℕ) (x : ℕ → ℚ) : ∃ k : ℕ, 0 < k ∧ ∀ j ∈ A, 0 < x j + k := by
  refine ⟨⌈∑ j ∈ A, |x j|⌉₊ + 1, Nat.succ_pos _, fun j hj => ?_⟩
  have h1 : |x j| ≤ ∑ i ∈ A, |x i| := Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) hj
  have h2 : ∑ i ∈ A, |x i| ≤ ⌈∑ i ∈ A, |x i|⌉₊ := Nat.le_ceil _
  have h3 := neg_abs_le (x j)
  push_cast
  linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.sum_mul_add_smul_finsetIndicator (A : Finset ℕ) (f x : ℕ → ℚ) (c : ℚ) :
    ∑ j ∈ A, f j * (x + c • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator A) j = ∑ j ∈ A, f j * x j + c * ∑ j ∈ A, f j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j hj; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator, hj]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.heightFunction_le_sum {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : B.IsAdmissible) {N : ℕ}
    (hP : ∀ u v : M →* Multiplicative ℕ, B.correction N u + B.correction N v ≤ B.correction N (u * v))
    {s : Finset (Submonoid M)} (hs : s ∈ B.charts) {x : ℕ → ℚ} (hx0 : ∀ j ∉ (B.cone s).support, x j = 0)
    {w : M →* Multiplicative ℕ} (hx : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) x) :
    B.correction N w ≤ ∑ j ∈ (B.cone s).support, (N : ℚ) ^ j * x j := by
  obtain ⟨v, -, hv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_interior_point hB hs
  obtain ⟨k, hk0, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_shift_pos (B.cone s).support x
  have hl1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.location_shift hB hs hx0 hx hv k hk
  have hl2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.location_shift hB hs (x := 0) (w := 1) (fun _ _ => rfl)
    (fun m => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm]) hv k (fun j _ => by simpa using hk0)
  rw [one_mul] at hl2
  have h := hP w (v ^ k)
  have e1 : B.correction N (v ^ k) = ∑ j ∈ (B.cone s).support, (N : ℚ) ^ j * ((0 : ℕ → ℚ) + (k : ℚ) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator (B.cone s).support) j := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.correction; rw [hl2]
  have e2 : B.correction N (w * v ^ k) = ∑ j ∈ (B.cone s).support, (N : ℚ) ^ j * (x + (k : ℚ) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.finsetIndicator (B.cone s).support) j := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.correction; rw [hl1]
  rw [e1, e2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.sum_mul_add_smul_finsetIndicator, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.sum_mul_add_smul_finsetIndicator] at h
  simp at h
  linarith

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.RationalEvaluation
