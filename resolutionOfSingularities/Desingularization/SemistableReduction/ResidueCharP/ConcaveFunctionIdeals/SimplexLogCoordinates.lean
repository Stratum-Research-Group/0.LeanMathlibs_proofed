import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SimplexMonoid
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

def simplexVertexSum (r : ℕ) : (Fin (r + 1) → ℤ) →+ (Fin r → ℤ) where
  toFun b i := b i.succ - b 0
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp only [Pi.add_apply]; ring

def consZeroHom (r : ℕ) : (Fin r → ℤ) →+ (Fin (r + 1) → ℤ) where
  toFun a := Fin.cons 0 a
  map_zero' := by funext i; refine Fin.cases ?_ (fun l => ?_) i <;> simp
  map_add' a b := by funext i; refine Fin.cases ?_ (fun l => ?_) i <;> simp

theorem simplexVertexSum_consZeroHom (r : ℕ) (a : Fin r → ℤ) : simplexVertexSum r (consZeroHom r a) = a := by
  funext i; simp [simplexVertexSum, consZeroHom]

theorem consZeroHom_simplexVertexSum_apply (r : ℕ) (b : Fin (r + 1) → ℤ) (i : Fin (r + 1)) : consZeroHom r (simplexVertexSum r b) i = b i - b 0 := by
  refine Fin.cases ?_ (fun l => ?_) i <;> simp [simplexVertexSum, consZeroHom]

theorem prod_pow_pi_single_one {n : ℕ} {M : Type*} [CommMonoid M] (X : Fin n → M) (i : Fin n) :
    ∏ l, X l ^ (Pi.single i 1 : Fin n → ℕ) l = X i := by
  rw [Finset.prod_eq_single i (fun l _ hl => by simp [hl]) (by simp)]; simp

theorem natCast_pi_single_one {n : ℕ} (i : Fin n) :
    (fun l => (((Pi.single i 1 : Fin n → ℕ) l : ℕ) : ℤ)) = (Pi.single i 1 : Fin n → ℤ) := by
  funext l; by_cases h : l = i <;> simp [h]

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem monomialTerm_inv_neg {r : ℕ} (e : Fin r → Kˣ) (q : k × (Fin r → ℤ)) : monomialTerm e (q.1⁻¹, -q.2) = (monomialTerm e q)⁻¹ := by
  unfold monomialTerm
  simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, map_inv₀, Units.val_inv_eq_inv_val, mul_inv]

theorem div_eq_mul_div_mul_inv_mul (T f a P w : K) (hf : f ≠ 0) (ha : a ≠ 0) (hP : P ≠ 0) (hw : w ≠ 0) :
    T / (a * P) = T * f / (a * (P * w)) * f⁻¹ * w := by
  field_simp

theorem exists_logCoordinates_simplex_of_isUnit (hCG : PointsOfLogChartGood vk) (hCE : ChartExponentMemUnitFaceGroup vk) (π : IdealSheaf vk K) (A : Subalgebra vk.integer K) {r c d : ℕ}
    (x : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (a₀ : k × (Fin r → ℤ)) (ϖ : kˣ) (h1 : vk (ϖ : k) < 1)
    (hch : IsLogChart π A x (simplexOMonoid vk (ϖ : k) r) y W a₀) (S : Subalgebra vk.integer K) (hS : S ∈ spec A)
    (hv : algebraMap k K (ϖ : k) ∈ nonunitsIn S) :
    ∃ C : LogCoordinates S (π S), ∀ q, q ∈ C.monoid ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * (ϖ : k) ^ q.2 i) ≤ 1 := by
  classical
  obtain ⟨C₀, φ, hφs, -, h3, h4, h5, -, -⟩ := hCG K π A r c d x _ y W a₀ hch S hS
  have hAS : A ≤ S := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hS
  obtain ⟨hPA, -⟩ := hch.2.2.1
  have hterm : ∀ q ∈ simplexOMonoid vk (ϖ : k) r, monomialTerm x q ∈ S := fun q hq =>
    hAS (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))))
  have hint : ∀ a : k, vk a ≤ 1 → algebraMap k K a ∈ S := fun a ha => S.algebraMap_mem (⟨a, ha⟩ : vk.integer)
  have hconst : ∀ a : k, vk a ≤ 1 → IsUnitIn S (algebraMap k K a) → vk a = 1 := by
    intro a ha hU
    by_contra hne
    refine hv.2 ⟨hv.1, by simp, ?_⟩
    rw [← map_inv₀]
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.algebraMap_mem_of_isUnitIn (lt_of_le_of_ne ha hne) hU _
  have hsg : ∀ i : Fin (r + 1), monomialTerm x (simplexTermPair ϖ 1 (Pi.single i 1)) = (simplexCoords ϖ x i : K) := fun i => by
    rw [monomialTerm_simplexTermPair, map_one, one_mul, prod_pow_pi_single_one]
  have hsm : ∀ i : Fin (r + 1), simplexTermPair ϖ 1 (Pi.single i 1) ∈ simplexOMonoid vk (ϖ : k) r := fun i =>
    simplexTermPair_mem_simplexOMonoid ϖ h1.le (by simp) _
  have hXS : ∀ i, (simplexCoords ϖ x i : K) ∈ S := fun i => hsg i ▸ hterm _ (hsm i)
  let I : Set (Fin (r + 1)) := {i | ¬ IsUnitIn S (simplexCoords ϖ x i : K)}
  have hJU : ∀ i, i ∉ I → simplexCoords ϖ x i ∈ unitSubgroup S := fun i hi => not_not.1 hi
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∈ I := by
    by_contra hne
    have : (algebraMapUnits ϖ : Kˣ) ∈ unitSubgroup S := by
      rw [← prod_simplexCoords ϖ x]
      exact Subgroup.prod_mem _ fun i _ => hJU i fun hi => hne ⟨i, hi⟩
    exact hv.2 this
  have hface : ∀ q ∈ simplexOMonoid vk (ϖ : k) r, q.1 ≠ 0 → IsUnitIn S (monomialTerm x q) → ∀ i ∈ I, ∀ i' ∈ I, consZeroHom r q.2 i = consZeroHom r q.2 i' := by
    intro q hq hq0 hU i hi i' hi'
    obtain ⟨a, b, ha, -, rfl⟩ := exists_eq_simplexTermPair_of_mem_simplexOMonoid ϖ q hq hq0
    rw [monomialTerm_simplexTermPair] at hU
    have hb := (isUnitIn_of_isUnitIn_mul_prod_pow S _ hXS (hint a ha) b hU).2
    have hz : ∀ l ∈ I, b l = 0 := fun l hl => by_contra fun h => hl (hb l h)
    have he : (simplexTermPair ϖ a b).2 = simplexVertexSum r (fun l => (b l : ℤ)) := rfl
    rw [he, consZeroHom_simplexVertexSum_apply, consZeroHom_simplexVertexSum_apply, hz i hi, hz i' hi']
  obtain ⟨j⟩ : Nonempty (Fin C₀.r ≃ {i // i ∈ I ∧ i ≠ i₀}) := by
    refine nonempty_fin_equiv_of_ker_const (φ.comp (simplexVertexSum r)) (hφs.comp fun a => ⟨_, simplexVertexSum_consZeroHom r a⟩) I i₀ ?_ ?_ ?_
    · have : simplexVertexSum r (fun _ => 1) = 0 := by funext i; simp [simplexVertexSum]
      rw [AddMonoidHom.comp_apply, this, map_zero]
    · intro l hl
      have h := h4 _ (hsm l) (by simp [simplexTermPair]) (by rw [hsg]; exact hJU l hl)
      have he : (simplexTermPair ϖ 1 (Pi.single l 1) : k × (Fin r → ℤ)).2 = simplexVertexSum r (fun i => (((Pi.single l 1 : Fin (r + 1) → ℕ) i : ℕ) : ℤ)) := rfl
      rw [he, natCast_pi_single_one] at h
      exact h
    · intro b hb i hi
      obtain ⟨a, ha0, haU⟩ := h5 _ hb
      have hm := hCE K π A r c d x _ y W a₀ hch S hS (a, simplexVertexSum r b) ha0 haU
      have hP : ∀ z ∈ AddSubgroup.closure {a | ∃ b ∈ simplexOMonoid vk (ϖ : k) r, b.1 ≠ 0 ∧ IsUnitIn S (monomialTerm x b) ∧ a = b.2},
          ∀ i ∈ I, ∀ i' ∈ I, consZeroHom r z i = consZeroHom r z i' := by
        intro z hz
        induction hz using AddSubgroup.closure_induction with
        | mem z hz =>
          obtain ⟨q, hq, hq0, hqU, rfl⟩ := hz
          exact hface q hq hq0 hqU
        | zero => intro i _ i' _; simp
        | add z z' _ _ ih ih' => intro i hi i' hi'; rw [map_add, Pi.add_apply, Pi.add_apply, ih i hi i' hi', ih' i hi i' hi']
        | neg z _ ih => intro i hi i' hi'; rw [map_neg, Pi.neg_apply, Pi.neg_apply, ih i hi i' hi']
      have := hP _ hm i hi i₀ hi₀
      rw [consZeroHom_simplexVertexSum_apply, consZeroHom_simplexVertexSum_apply] at this
      linarith
  let e' : Fin C₀.r → Kˣ := fun l => simplexCoords ϖ x (j l).1
  let u : Kˣ := ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), simplexCoords ϖ x i
  have hu : u ∈ unitSubgroup S := Subgroup.prod_mem _ fun i hi => hJU i (Finset.mem_filter.1 hi).2
  have hE0 : simplexCoords ϖ e' 0 = simplexCoords ϖ x i₀ * u := by
    show algebraMapUnits ϖ * (∏ l, e' l)⁻¹ = _
    rw [mul_inv_eq_iff_eq_mul, ← prod_simplexCoords ϖ x, prod_eq_mul_prod_mul_prod_compl I i₀ hi₀ j (simplexCoords ϖ x)]
    show simplexCoords ϖ x i₀ * (∏ l, e' l) * u = simplexCoords ϖ x i₀ * u * ∏ l, e' l
    rw [mul_right_comm]
  have hES : ∀ l, (simplexCoords ϖ e' l : K) ∈ nonunitsIn S := by
    intro l
    refine Fin.cases ?_ (fun l => ?_) l
    · rw [hE0, Units.val_mul]
      exact ⟨mul_mem (hXS _) hu.1, fun h => hi₀ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.isUnitIn_of_isUnitIn_mul (hXS _) hu.1 h)⟩
    · exact ⟨hXS _, (j l).2.1⟩
  have hA : ∀ q ∈ simplexOMonoid vk (ϖ : k) C₀.r, q.1 ≠ 0 → monomialTerm e' q ∈ S ∧ (IsUnitIn S (monomialTerm e' q) → q.2 = 0 ∧ vk q.1 = 1) := by
    intro q hq hq0
    obtain ⟨a, b, ha, -, rfl⟩ := exists_eq_simplexTermPair_of_mem_simplexOMonoid ϖ q hq hq0
    rw [monomialTerm_simplexTermPair]
    refine ⟨mul_mem (hint a ha) (coe_prod_pow_mem_subalgebra S _ (fun l => (hES l).1) b _), fun hU => ?_⟩
    obtain ⟨hU1, hU2⟩ := isUnitIn_of_isUnitIn_mul_prod_pow S _ (fun l => (hES l).1) (hint a ha) b hU
    have hb : ∀ l, b l = 0 := fun l => by_contra fun h => (hES l).2 (hU2 l h)
    refine ⟨funext fun l => ?_, ?_⟩
    · show (b l.succ : ℤ) - b 0 = 0
      rw [hb, hb]; simp
    · show vk (a * (ϖ : k) ^ b 0) = 1
      rw [hb, pow_zero, mul_one]; exact hconst a ha hU1
  have hB : ∀ q ∈ C₀.monoid, q.1 ≠ 0 → ∃ q' ∈ simplexOMonoid vk (ϖ : k) C₀.r, q'.1 ≠ 0 ∧ IsUnitIn S (monomialTerm C₀.e q / monomialTerm e' q') := by
    intro q hq hq0
    obtain ⟨p, hp, f, -, hp0, -, hfU, hU⟩ := h3 q hq hq0
    obtain ⟨a, b, ha, ha0, rfl⟩ := exists_eq_simplexTermPair_of_mem_simplexOMonoid ϖ p hp hp0
    let b' : Fin (C₀.r + 1) → ℕ := Fin.cons (b i₀) fun l => b (j l).1
    let w : Kˣ := (∏ i ∈ Finset.univ.filter (fun i => i ∉ I), simplexCoords ϖ x i ^ b i) * (u ^ b i₀)⁻¹
    have hw : w ∈ unitSubgroup S := mul_mem (Subgroup.prod_mem _ fun i hi => pow_mem (hJU i (Finset.mem_filter.1 hi).2) _)
      (inv_mem (pow_mem hu _))
    have hP : ∏ i, simplexCoords ϖ x i ^ b i = (∏ l, simplexCoords ϖ e' l ^ b' l) * w := by
      rw [prod_eq_mul_prod_mul_prod_compl I i₀ hi₀ j (fun i => simplexCoords ϖ x i ^ b i), Fin.prod_univ_succ, hE0]
      have : ∀ l : Fin C₀.r, simplexCoords ϖ e' l.succ ^ b' l.succ = simplexCoords ϖ x (j l).1 ^ b (j l).1 := fun l => rfl
      simp only [this]
      show _ = (simplexCoords ϖ x i₀ * u) ^ b i₀ * _ * (_ * (u ^ b i₀)⁻¹)
      rw [mul_pow]
      have hc : u ^ b i₀ * (u ^ b i₀)⁻¹ = 1 := mul_inv_cancel _
      calc _ = simplexCoords ϖ x i₀ ^ b i₀ * (∏ l, simplexCoords ϖ x (j l).1 ^ b (j l).1) *
            (∏ i ∈ Finset.univ.filter (fun i => i ∉ I), simplexCoords ϖ x i ^ b i) * (u ^ b i₀ * (u ^ b i₀)⁻¹) := by rw [hc, mul_one]
        _ = _ := by ac_rfl
    refine ⟨simplexTermPair ϖ a b', simplexTermPair_mem_simplexOMonoid ϖ h1.le ha _, mul_ne_zero ha0 (pow_ne_zero _ ϖ.ne_zero), ?_⟩
    rw [monomialTerm_simplexTermPair, hP, Units.val_mul] at hU
    rw [monomialTerm_simplexTermPair]
    have ha' : algebraMap k K a ≠ 0 := by simpa using ha0
    have he : monomialTerm C₀.e q / (algebraMap k K a * ((∏ l, simplexCoords ϖ e' l ^ b' l : Kˣ) : K)) =
        monomialTerm C₀.e q * monomialTerm x f / (algebraMap k K a * (((∏ l, simplexCoords ϖ e' l ^ b' l : Kˣ) : K) * (w : K))) * (monomialTerm x f)⁻¹ * (w : K) := by
      exact div_eq_mul_div_mul_inv_mul _ _ _ _ _ hfU.2.1 ha' (Units.ne_zero _) w.ne_zero
    rw [he]
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.isUnitIn_mul (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.isUnitIn_mul hU (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.isUnitIn_inv hfU)) hw
  have hmem : ∀ q : k × (Fin C₀.r → ℤ), q ∈ polytopeMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.standardSimplexVertex ϖ C₀.r) ↔ q ∈ simplexOMonoid vk (ϖ : k) C₀.r :=
    fun q => Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mem_polytopeMonoid_standardSimplexVertex_iff ϖ C₀.r q
  have hUq : ∀ q ∈ simplexOMonoid vk (ϖ : k) C₀.r, q.1 ≠ 0 → (q.1⁻¹, -q.2) ∈ simplexOMonoid vk (ϖ : k) C₀.r → IsUnitIn S (monomialTerm e' q) := by
    intro q hq hq0 hq'
    have h := (hA _ hq' (inv_ne_zero hq0)).1
    rw [monomialTerm_inv_neg] at h
    exact ⟨(hA q hq hq0).1, mul_ne_zero (by simpa using hq0) (Units.ne_zero _), h⟩
  have hN : ∀ f ∈ ({f | ∃ q ∈ polytopeMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.standardSimplexVertex ϖ C₀.r), q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.standardSimplexVertex ϖ C₀.r) ∧ f = monomialTerm e' q} ∪
      Set.range C₀.y : Set K), f ∈ nonunitsIn S := by
    rintro f (⟨q, hq, hq0, hqn, rfl⟩ | hy)
    · rw [hmem] at hq hqn
      refine ⟨(hA q hq hq0).1, fun hU => hqn ?_⟩
      obtain ⟨h6, h7⟩ := (hA q hq hq0).2 hU
      refine ⟨by simp [h7], fun i => ?_⟩
      simp [h6, h7]
    · rw [C₀.maxl]; exact Submodule.subset_span (Or.inr hy)
  refine ⟨{ r := C₀.r, c := C₀.c, d := C₀.d, m := C₀.r + 1, e := e', t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.standardSimplexVertex ϖ C₀.r, y := C₀.y, W := C₀.W
            hor := fun h => absurd h (Nat.succ_ne_zero _)
            sharp := ?_, maxl := ?_, res := C₀.res, sep := C₀.sep, dim := C₀.dim, bdry := C₀.bdry }, fun q => Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mem_polytopeMonoid_standardSimplexVertex_iff ϖ C₀.r q⟩
  · intro q hq hq0 hq'
    rw [hmem] at hq hq'
    exact ((hA q hq hq0).2 (hUq q hq hq0 hq')).1
  · apply Set.Subset.antisymm
    · rw [C₀.maxl]
      refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
      rintro f (⟨q, hq, hq0, hqn, rfl⟩ | hy)
      · obtain ⟨q', hq', hq'0, hU⟩ := hB q hq hq0
        have hT : monomialTerm e' q' ≠ 0 := mul_ne_zero (by simpa using hq'0) (Units.ne_zero _)
        have he : monomialTerm C₀.e q = (⟨_, hU.1⟩ : S) • monomialTerm e' q' := by
          show _ = monomialTerm C₀.e q / monomialTerm e' q' * monomialTerm e' q'
          rw [div_mul_cancel₀ _ hT]
        rw [he]
        refine Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨q', (hmem _).2 hq', hq'0, fun hin => ?_, rfl⟩))
        have hU' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.isUnitIn_mul hU (hUq q' hq' hq'0 ((hmem _).1 hin))
        rw [div_mul_cancel₀ _ hT] at hU'
        have hn : monomialTerm C₀.e q ∈ nonunitsIn S := by
          rw [C₀.maxl]; exact Submodule.subset_span (Or.inl ⟨q, hq, hq0, hqn, rfl⟩)
        exact hn.2 hU'
      · exact Submodule.subset_span (Or.inr hy)
    · have : Submodule.span S _ ≤ Submodule.span S _ := Submodule.span_le.2 fun f hf => by
        have := hN f hf; rw [C₀.maxl] at this; exact this
      rw [C₀.maxl]
      exact SetLike.coe_subset_coe.2 this

theorem exists_logCoordinates_simplex_of_ne_zero (hCG : PointsOfLogChartGood vk) (hCE : ChartExponentMemUnitFaceGroup vk) (π : IdealSheaf vk K) (A : Subalgebra vk.integer K) {r c d : ℕ}
    (x : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (a₀ : k × (Fin r → ℤ)) (ϖ : k) (h0 : ϖ ≠ 0) (h1 : vk ϖ < 1)
    (hch : IsLogChart π A x (simplexOMonoid vk ϖ r) y W a₀) : ∀ S ∈ spec A, algebraMap k K ϖ ∈ nonunitsIn S →
    ∃ C : LogCoordinates S (π S), ∀ q, q ∈ C.monoid ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * ϖ ^ q.2 i) ≤ 1 :=
  fun S hS hv => exists_logCoordinates_simplex_of_isUnit hCG hCE π A x y W a₀ (Units.mk0 ϖ h0) h1 hch S hS hv
end

end Desingularization.SemistableReduction.LevelIdeals
