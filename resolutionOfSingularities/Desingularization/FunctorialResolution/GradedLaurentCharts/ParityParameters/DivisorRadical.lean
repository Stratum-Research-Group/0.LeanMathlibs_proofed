import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.DivisorRadical
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.le_piInverted : R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.monomialInverse_mem_piInverted : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := Algebra.subset_adjoin (Or.inr rfl)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.pi_mul_monomialInverse (hc : cπ ≠ 0) : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ = 1 := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]; rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.exists_pow_mul_mem (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hh : h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ) : ∃ m : ℕ, (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m * h ∈ R := by
  induction hh using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · refine ⟨1, ?_⟩
      rw [Set.mem_singleton_iff.mp hx, pow_one, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.pi_mul_monomialInverse hc]; exact R.one_mem
  | algebraMap c => exact ⟨0, by simpa using R.algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    obtain ⟨m1, h1⟩ := hx
    obtain ⟨m2, h2⟩ := hy
    refine ⟨m1 + m2, ?_⟩
    have e : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (m1 + m2) * (x + y) =
        (single nπ cπ) ^ m2 * ((single nπ cπ) ^ m1 * x) + (single nπ cπ) ^ m1 * ((single nπ cπ) ^ m2 * y) := by
      ring
    rw [e]
    exact R.add_mem (R.mul_mem (R.pow_mem hπ _) h1) (R.mul_mem (R.pow_mem hπ _) h2)
  | mul x y _ _ hx hy =>
    obtain ⟨m1, h1⟩ := hx
    obtain ⟨m2, h2⟩ := hy
    refine ⟨m1 + m2, ?_⟩
    have e : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (m1 + m2) * (x * y) =
        ((single nπ cπ) ^ m1 * x) * ((single nπ cπ) ^ m2 * y) := by ring
    rw [e]; exact R.mul_mem h1 h2

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.MemDivisorRadical (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Prop :=
  ∃ n : ℕ, ∃ h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ, x ^ n = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.mem_divisorIdeal_of (D : Fin r) {x : R} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.MemDivisorRadical D R cπ nπ x) : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ := by
  obtain ⟨n, h, hh, he⟩ := hx
  refine Ideal.subset_span ⟨n + 1, h * x, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ).mul_mem hh (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.le_piInverted x.2), ?_, Nat.succ_pos n⟩
  rw [pow_succ, he, mul_assoc]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.memDivisorRadical_of_mem (D : Fin r) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) {x : R} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.MemDivisorRadical D R cπ nπ x := by
  let ι := Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.le_piInverted (R := R) (cπ := cπ) (nπ := nπ))
  let I0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ) := Ideal.span {⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.le_piInverted hu⟩}
  let J : Ideal R := I0.radical.comap ι
  have hJ : ∀ y : R, y ∈ J → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.MemDivisorRadical D R cπ nπ y := by
    intro y hy
    obtain ⟨n, hn⟩ := hy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn
    refine ⟨n, c, c.2, ?_⟩
    have e := congrArg Subtype.val hc
    have e2 : ((ι y ^ n : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ n := by
      rw [SubmonoidClass.coe_pow]; rfl
    rw [e2] at e
    rw [← e]
    exact mul_comm _ _
  have hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ J := by
    refine Ideal.span_le.mpr ?_
    rintro y ⟨N, h, hh, he, -⟩
    refine ⟨N, Ideal.mem_span_singleton'.mpr ⟨⟨h, hh⟩, Subtype.ext ?_⟩⟩
    show h * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D = ((ι y ^ N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    rw [SubmonoidClass.coe_pow]
    show h * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D = (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N
    rw [he, mul_comm]
  exact hJ x (hle hx)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.mem_divisorIdeal_of_pi_mul (D : Fin r) (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) {t : R}
    (ht : (⟨_, hπ⟩ : R) * t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ) : t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ := by
  obtain ⟨n, h, hh, he⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.memDivisorRadical_of_mem D hu ht
  change ((single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ^ n = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h at he
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.mem_divisorIdeal_of D ⟨n, h * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ^ n,
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ).mul_mem hh ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ).pow_mem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.monomialInverse_mem_piInverted _), ?_⟩
  calc (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ n = ((single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ) ^ n * (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ n := by
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.pi_mul_monomialInverse hc, one_pow, one_mul]
    _ = ((single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ^ n * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ^ n := by ring
    _ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * (h * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ^ n) := by rw [he, mul_assoc]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.coordinate_mem_divisorIdeal (D : Fin r) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, hu⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.mem_divisorIdeal_of D ⟨1, 1, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ).one_mem, by rw [pow_one, mul_one]⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.divisorIdeal_le_of_coordinate_mem (D : Fin r) (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R)
    (q : Ideal R) [hq : q.IsPrime] (hπq : (⟨_, hπ⟩ : R) ∉ q) (huq : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, hu⟩ : R) ∈ q) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ q := by
  intro x hx
  obtain ⟨n, h, hh, he⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.memDivisorRadical_of_mem D hu hx
  obtain ⟨m, hm⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.exists_pow_mul_mem hc hπ hh
  have e : (⟨_, hπ⟩ : R) ^ m * x ^ n = (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, hu⟩ : R) * ⟨_, hm⟩ := by
    apply Subtype.ext
    show (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ n = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * ((single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m * h)
    rw [he]; ring
  have hmem : (⟨_, hπ⟩ : R) ^ m * x ^ n ∈ q := by rw [e]; exact q.mul_mem_right _ huq
  rcases hq.mem_or_mem hmem with h1 | h1
  · exact absurd (hq.mem_of_pow_mem _ h1) hπq
  · exact hq.mem_of_pow_mem _ h1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.eq_coordinate_mul_of_odd {Dset : Finset (Fin r)} (hRoot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset) (hu : ∀ E ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E ∈ R)
    {D : Fin r} (hD : D ∈ Dset) {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ R) {lam : Fin r → ℤ} (hl : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam)
    (ho : Odd (lam D)) : ∃ h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ, f = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h := by
  obtain ⟨v, hv, v', -, g, hg, -, -, -, hfe⟩ := hRoot f hf lam hl
  rw [← Finset.mul_prod_erase Dset (fun E => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E ^ Int.toNat (lam E % 2)) hD, Int.odd_iff.mp ho] at hfe
  refine ⟨(∏ E ∈ Dset.erase D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E ^ Int.toNat (lam E % 2)) * v * g, ?_, ?_⟩
  · exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ).mul_mem ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ).mul_mem ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ).prod_mem fun E hE =>
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ).pow_mem (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.le_piInverted (hu E (Finset.mem_of_mem_erase hE))) _) hv) hg
  · rw [hfe, show Int.toNat 1 = 1 from rfl, pow_one]; ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.eq_coordinate_mul_coordinate_of_odd {Dset : Finset (Fin r)} (hRoot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset) (hu : ∀ E ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E ∈ R)
    {D D' : Fin r} (hD : D ∈ Dset) (hD' : D' ∈ Dset) (hne : D' ≠ D) {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ R)
    {lam : Fin r → ℤ} (hl : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam) (ho : Odd (lam D)) (ho' : Odd (lam D')) :
    ∃ h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ, f = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' * h := by
  obtain ⟨v, hv, v', -, g, hg, -, -, -, hfe⟩ := hRoot f hf lam hl
  rw [← Finset.mul_prod_erase Dset (fun E => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E ^ Int.toNat (lam E % 2)) hD,
    ← Finset.mul_prod_erase (Dset.erase D) (fun E => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E ^ Int.toNat (lam E % 2))
      (Finset.mem_erase.mpr ⟨hne, hD'⟩), Int.odd_iff.mp ho, Int.odd_iff.mp ho'] at hfe
  refine ⟨(∏ E ∈ (Dset.erase D).erase D', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E ^ Int.toNat (lam E % 2)) * v * g, ?_, ?_⟩
  · exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ).mul_mem ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ).mul_mem ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ).prod_mem fun E hE =>
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ).pow_mem (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.le_piInverted (hu E (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hE)))) _)
      hv) hg
  · rw [hfe, show Int.toNat 1 = 1 from rfl, pow_one, pow_one]; ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.oddIdeal_le_divisorIdeal {Dset : Finset (Fin r)} (hRoot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset) (hu : ∀ E ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E ∈ R)
    {D : Fin r} (hD : D ∈ Dset) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ := by
  refine Ideal.span_le.mpr ?_
  rintro f ⟨lam, hl, ho⟩
  obtain ⟨h, hh, he⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.eq_coordinate_mul_of_odd hRoot hu hD f.2 hl ho
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.mem_divisorIdeal_of D ⟨1, h, hh, by rw [pow_one]; exact he⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.DivisorRadical
