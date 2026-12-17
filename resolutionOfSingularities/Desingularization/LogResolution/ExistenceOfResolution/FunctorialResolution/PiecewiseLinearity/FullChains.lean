import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.RationalEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.FullChains
universe u

section

open Polynomial

variable {M : Type u} [CommMonoid M]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.chainLinearMap (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (s : Finset (Submonoid M)) : (ℕ → ℚ) →ₗ[ℚ] (M → ℚ) where
  toFun x m := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) x
  map_add' x y := by funext m; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_add]
  map_smul' c x := by funext m; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_smul]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (s : Finset (Submonoid M)) : Prop :=
  s ∈ B.charts ∧ ∀ w : M →* Multiplicative ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w ∈ LinearMap.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.chainLinearMap B s)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.restrictTo (A : Finset ℕ) (x : ℕ → ℚ) : ℕ → ℚ := fun j => if j ∈ A then x j else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.restrictTo_eq_zero (A : Finset ℕ) (x : ℕ → ℚ) : ∀ j ∉ A, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.restrictTo A x j = 0 := by
  intro j hj
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.restrictTo, hj]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_restrictTo (A : Finset ℕ) (l x : ℕ → ℚ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.restrictTo A x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.restrictTo
  apply Finset.sum_congr rfl
  intro j hj
  simp [hj]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_mem_range_iff (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (s : Finset (Submonoid M)) (w : M →* Multiplicative ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w ∈ LinearMap.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.chainLinearMap B s) ↔
      ∃ x : ℕ → ℚ, (∀ j ∉ (B.cone s).support, x j = 0) ∧ ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) x := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.restrictTo _ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.restrictTo_eq_zero _ x, fun m => ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_restrictTo, ← hx]
    rfl
  · rintro ⟨x, -, hx⟩
    exact ⟨x, funext fun m => (hx m).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_prod {ι : Type*} (S : Finset ι) (f : ι → M →* Multiplicative ℕ) (m : M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (∏ i ∈ S, f i) m = ∑ i ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (f i) m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat]
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_mul, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_generic_valuation {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : B.IsAdmissible) :
    ∃ v : M →* Multiplicative ℕ, ∀ s ∈ B.charts, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat v ∈ LinearMap.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.chainLinearMap B s) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s := by
  classical
  have hfin := hB.1
  set NF := hfin.toFinset.filter (fun s => ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s)
  have hW : ∀ s, ∃ w : M →* Multiplicative ℕ, s ∈ NF → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w ∉ LinearMap.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.chainLinearMap B s) := by
    intro s
    by_cases hs : s ∈ NF
    · have h := (Finset.mem_filter.1 hs)
      have hch : s ∈ B.charts := hfin.mem_toFinset.1 h.1
      have : ¬ ∀ w : M →* Multiplicative ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w ∈ LinearMap.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.chainLinearMap B s) :=
        fun hh => h.2 ⟨hch, hh⟩
      push Not at this
      obtain ⟨w, hw⟩ := this
      exact ⟨w, fun _ => hw⟩
    · exact ⟨1, fun h => absurd h hs⟩
  choose W hW using hW
  have hLam : ∀ s, ∃ f : Module.Dual ℚ (M → ℚ), s ∈ NF →
      f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (W s)) ≠ 0 ∧ ∀ g ∈ LinearMap.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.chainLinearMap B s), f g = 0 := by
    intro s
    by_cases hs : s ∈ NF
    · obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (hW s hs) inferInstance
      refine ⟨f, fun _ => ⟨hf1, fun g hg => ?_⟩⟩
      have := Submodule.mem_map_of_mem (f := f) hg
      rw [hf2] at this
      exact (Submodule.mem_bot ℚ).1 this
    · exact ⟨0, fun h => absurd h hs⟩
  choose Lf hLf using hLam
  set n := NF.card
  let e := NF.equivFin
  let Wf : Fin n → M →* Multiplicative ℕ := fun i => W (e.symm i)
  let P : Finset (Submonoid M) → ℚ[X] := fun s => ∑ i : Fin n, C (Lf s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (Wf i))) * X ^ (i : ℕ)
  have hPne : ∀ s (hs : s ∈ NF), P s ≠ 0 := by
    intro s hs hP
    have hc := congrArg (fun p => p.coeff ((e ⟨s, hs⟩ : Fin n) : ℕ)) hP
    simp only [P, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single (e ⟨s, hs⟩)] at hc
    · simp only [if_true] at hc
      have : Wf (e ⟨s, hs⟩) = W s := by simp [Wf]
      rw [this] at hc
      exact (hLf s hs).1 hc
    · intro i _ hi
      rw [if_neg]
      intro h
      exact hi (Fin.ext h).symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  let bad : Finset ℚ := NF.attach.biUnion (fun s => (P s.1).roots.toFinset)
  obtain ⟨k, hk⟩ :=
    Infinite.exists_notMem_finset (bad.preimage (Nat.cast : ℕ → ℚ) Nat.cast_injective.injOn)
  refine ⟨∏ i : Fin n, Wf i ^ (k ^ (i : ℕ)), fun s hs hmem => ?_⟩
  by_contra hfull
  have hsNF : s ∈ NF := Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hs, hfull⟩
  have h0 := (hLf s hsNF).2 _ hmem
  have hval : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (∏ i : Fin n, Wf i ^ (k ^ (i : ℕ))) =
      ∑ i : Fin n, ((k : ℚ) ^ (i : ℕ)) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (Wf i) := by
    funext m
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_prod]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_pow]
  rw [hval, map_sum] at h0
  simp only [map_smul, smul_eq_mul] at h0
  have hroot : (P s).IsRoot (k : ℚ) := by
    simp only [Polynomial.IsRoot, P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h0]
    apply Finset.sum_congr rfl
    intro i _
    ring
  apply hk
  rw [Finset.mem_preimage]
  exact Finset.mem_biUnion.2 ⟨⟨s, hsNF⟩, Finset.mem_attach _ _,
    Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hPne s hsNF)).2 hroot)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.FullChains
