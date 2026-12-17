import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.GradedRing
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.LargestHomogeneousSubideal
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ZeroPartParameters
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}

attribute [local instance 2000] LinearOrder.toDecidableEq

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialInverse_eq_monomialPower_neg_one (c : K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower c n (-1) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, neg_one_smul, zpow_neg_one]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_one (c : K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower c n 1 = single n c := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, one_smul, zpow_one]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_natCast_mem {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S) (N : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ (N : ℤ) ∈ S := by
  induction N with
  | zero => rw [Nat.cast_zero, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero]; exact S.one_mem
  | succ N ih => rw [Nat.cast_succ, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_one]; exact S.mul_mem ih hπ

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted : R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialInverse_mem_piInverted : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := Algebra.subset_adjoin (Or.inr rfl)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_mem_piInverted (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (a : ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_mem hc (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted hπ) _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialInverse_mem_piInverted a

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_piInverted_iff (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} :
    y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ ↔ ∃ x ∈ R, ∃ N : ℕ, y = x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ (-(N : ℤ)) := by
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact ⟨y, hy, 0, by rw [Nat.cast_zero, neg_zero, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero, mul_one]⟩
      · rw [Set.mem_singleton_iff] at hy; subst hy
        exact ⟨1, R.one_mem, 1, by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialInverse_eq_monomialPower_neg_one, one_mul, Nat.cast_one]⟩
    | algebraMap c =>
      exact ⟨algebraMap k _ c, R.algebraMap_mem c, 0, by rw [Nat.cast_zero, neg_zero, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero, mul_one]⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx, N, rfl⟩ := ha
      obtain ⟨x', hx', N', rfl⟩ := hb
      refine ⟨x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ N' + x' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ N,
        R.add_mem (R.mul_mem hx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_natCast_mem hc hπ N')) (R.mul_mem hx' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_natCast_mem hc hπ N)), N + N', ?_⟩
      rw [add_mul, mul_assoc, mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc]
      have e1 : (N' : ℤ) + -((N + N' : ℕ) : ℤ) = -N := by push_cast; ring
      have e2 : (N : ℤ) + -((N + N' : ℕ) : ℤ) = -N' := by push_cast; ring
      rw [e1, e2]
    | mul a b _ _ ha hb =>
      obtain ⟨x, hx, N, rfl⟩ := ha
      obtain ⟨x', hx', N', rfl⟩ := hb
      refine ⟨x * x', R.mul_mem hx hx', N + N', ?_⟩
      rw [mul_mul_mul_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc]
      congr 2; push_cast; ring
  · rintro ⟨x, hx, N, rfl⟩
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted hx) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_mem_piInverted hc hπ _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isHomogeneousOfDegree_monomialPower (c : K) (n : Fin r → ℤ) (a : ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower c n a) (a • n) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_monomialPower c n a

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isGradedSubalgebra_piInverted (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ) := by
  intro f hf n
  obtain ⟨x, hx, N, rfl⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_piInverted_iff hc hπ).1 hf
  have h := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_homogeneous n x (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isHomogeneousOfDegree_monomialPower cπ nπ (-(N : ℤ)))
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component] at h
  rw [h]
  exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted (hR x hx _)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_mem_piInverted hc hπ _)

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.coordinateInPiInverted (D : Fin r) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted hu⟩

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.coordinateIdeal (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) : Ideal R :=
  (Ideal.radical (Ideal.span {(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.coordinateInPiInverted D hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ)})).comap (Subalgebra.inclusion _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted).toRingHom

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.divisorIdeal_eq_comap (D : Fin r) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.coordinateIdeal D R cπ nπ hu := by
  apply le_antisymm
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal, Ideal.span_le]
    rintro f ⟨N, h, hh, hf, hN⟩
    rw [SetLike.mem_coe, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.coordinateIdeal, Ideal.mem_comap]
    refine ⟨N, Ideal.mem_span_singleton'.2 ⟨⟨h, hh⟩, ?_⟩⟩
    apply Subtype.ext
    show h * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D = (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N
    rw [hf, mul_comm]
  · intro f hf
    obtain ⟨n, hn⟩ := hf
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hn
    have ha' : (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D = (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ n := by
      have := congrArg Subtype.val ha
      simpa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.coordinateInPiInverted] using this
    apply Ideal.subset_span
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      refine ⟨1, a * (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), Subalgebra.mul_mem _ a.2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted f.2), ?_, one_pos⟩
      rw [pow_one, ← mul_assoc, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D), ha', pow_zero, one_mul]
    · exact ⟨n, a, a.2, by rw [← ha', mul_comm], hpos⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_iff (D : Fin r) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) (f : R) :
    f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ↔ ∃ N : ℕ, 0 < N ∧ ∃ h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ, (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h := by
  constructor
  · intro hf
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.divisorIdeal_eq_comap D hu] at hf
    obtain ⟨n, hn⟩ := hf
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hn
    have ha' : (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D = (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ n := by
      have := congrArg Subtype.val ha
      simpa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.coordinateInPiInverted] using this
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      refine ⟨1, one_pos, a * (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), Subalgebra.mul_mem _ a.2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted f.2), ?_⟩
      rw [pow_one, ← mul_assoc, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D), ha', pow_zero, one_mul]
    · exact ⟨n, hpos, a, a.2, by rw [← ha', mul_comm]⟩
  · rintro ⟨N, hN, h, hh, hf⟩
    exact Ideal.subset_span ⟨N, h, hh, hf, hN⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_iff_exists_mul_pow (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (D : Fin r) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) (f : R) :
    f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ↔
      ∃ N : ℕ, 0 < N ∧ ∃ c ∈ R, ∃ M : ℕ, (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ M = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * c := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_iff D hu]
  constructor
  · rintro ⟨N, hN, h, hh, hf⟩
    obtain ⟨x, hx, M, rfl⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_piInverted_iff hc hπ).1 hh
    refine ⟨N, hN, x, hx, M, ?_⟩
    rw [hf, mul_assoc, mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc, neg_add_cancel, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero, mul_one]
  · rintro ⟨N, hN, c, hcR, M, hf⟩
    refine ⟨N, hN, c * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ (-(M : ℤ)), Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted hcR) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_mem_piInverted hc hπ _), ?_⟩
    rw [← mul_assoc, ← hf, mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc, add_neg_cancel, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero, mul_one]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isHomogeneousIdeal_divisorIdeal (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (D : Fin r)
    (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ) := by
  have hZ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isGradedSubalgebra_piInverted hR hc hπ
  let := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.gradedRing hZ
  have hspan : (Ideal.span {(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.coordinateInPiInverted D hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ)}).IsHomogeneous (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ)) := by
    apply Ideal.homogeneous_span
    rintro x rfl
    exact ⟨toLex (Pi.single D 1), (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_homogeneousComponent _ _).2 (by rw [ofLex_toLex]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _)⟩
  have hrad := hspan.radical
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.divisorIdeal_eq_comap D hu]
  intro f hf n h
  have := hrad (toLex n) (Ideal.mem_comap.1 hf)
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.decompose_apply_eq_component hZ _ (toLex n), ofLex_toLex] at this
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.coordinateIdeal, Ideal.mem_comap]
  have heq : (Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted (R := R) (cπ := cπ) (nπ := nπ))).toRingHom (⟨_, h⟩ : R) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hZ n ((Subalgebra.inclusion _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted).toRingHom f) := Subtype.ext rfl
  rw [heq]; exact this

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
