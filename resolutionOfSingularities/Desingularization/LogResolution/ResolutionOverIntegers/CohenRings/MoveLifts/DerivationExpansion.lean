import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.DerivationLocalization
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LogCoordinateJacobian

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

namespace DerivationExpansion

def HasDerivationExpansion (S : Type*) [CommRing S] [Algebra S K] (R : Subalgebra k K) {d : ℕ} (W : Fin d → K) (f : K) : Prop :=
  f ∈ R ∧ ∃ g : Fin d → K, (∀ t, g t ∈ R) ∧ ∀ D : Derivation S K K, D f = ∑ t, g t * D (W t)

variable {S : Type*} [CommRing S] [Algebra S K] {R : Subalgebra k K} {d : ℕ} {W : Fin d → K}

theorem hasDerivationExpansion_basis (hW : ∀ t, W t ∈ R) (t : Fin d) : HasDerivationExpansion S R W (W t) := by
  classical
  refine ⟨hW t, fun s => if s = t then 1 else 0, fun s => ?_, fun D => ?_⟩
  · dsimp only
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  · simp

theorem hasDerivationExpansion_add {f f' : K} (h : HasDerivationExpansion S R W f) (h' : HasDerivationExpansion S R W f') : HasDerivationExpansion S R W (f + f') := by
  obtain ⟨hf, g, hg, hD⟩ := h
  obtain ⟨hf', g', hg', hD'⟩ := h'
  refine ⟨R.add_mem hf hf', fun t => g t + g' t, fun t => R.add_mem (hg t) (hg' t), fun D => ?_⟩
  rw [map_add, hD, hD', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem hasDerivationExpansion_mul {f f' : K} (h : HasDerivationExpansion S R W f) (h' : HasDerivationExpansion S R W f') : HasDerivationExpansion S R W (f * f') := by
  obtain ⟨hf, g, hg, hD⟩ := h
  obtain ⟨hf', g', hg', hD'⟩ := h'
  refine ⟨R.mul_mem hf hf', fun t => f * g' t + f' * g t,
    fun t => R.add_mem (R.mul_mem hf (hg' t)) (R.mul_mem hf' (hg t)), fun D => ?_⟩
  rw [Derivation.leibniz, hD, hD', smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem hasDerivationExpansion_zero : HasDerivationExpansion S R W 0 :=
  ⟨R.zero_mem, fun _ => 0, fun _ => R.zero_mem, fun D => by simp⟩

theorem hasDerivationExpansion_one : HasDerivationExpansion S R W 1 :=
  ⟨R.one_mem, fun _ => 0, fun _ => R.zero_mem, fun D => by simp⟩

theorem hasDerivationExpansion_pow_char {p : ℕ} [CharP K p] {c : K} (hc : c ∈ R) : HasDerivationExpansion S R W (c ^ p) :=
  ⟨R.pow_mem hc p, fun _ => 0, fun _ => R.zero_mem, fun D => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]
    simp⟩

theorem hasDerivationExpansion_pow {f : K} (h : HasDerivationExpansion S R W f) (n : ℕ) : HasDerivationExpansion S R W (f ^ n) := by
  induction n with
  | zero => simpa using (hasDerivationExpansion_one : HasDerivationExpansion S R W 1)
  | succ n ih => rw [pow_succ]; exact hasDerivationExpansion_mul ih h

theorem hasDerivationExpansion_sum_monomial_mul_pow_char {p : ℕ} [CharP K p] (hW : ∀ t, W t ∈ R) {B : Type*} (s : Finset B) (e : B → Fin d → ℕ)
    (c : B → K) (hc : ∀ b, c b ∈ R) :
    HasDerivationExpansion S R W (∑ b ∈ s, (∏ i, W i ^ e b i) * c b ^ p) := by
  refine Finset.sum_induction _ (HasDerivationExpansion S R W) (fun a b ha hb => hasDerivationExpansion_add ha hb) hasDerivationExpansion_zero fun b _ => ?_
  refine hasDerivationExpansion_mul ?_ (hasDerivationExpansion_pow_char (hc b))
  exact Finset.prod_induction _ (HasDerivationExpansion S R W) (fun a b ha hb => hasDerivationExpansion_mul ha hb) hasDerivationExpansion_one
    fun i _ => hasDerivationExpansion_pow (hasDerivationExpansion_basis hW i) _

end DerivationExpansion

theorem isUnitIn_det_derivation_logCoordinates [Desingularization.LogResolution.FFiniteCharPos k] {S : Type*} [CommRing S] [Algebra S K] {R : Subalgebra k K} {πR : Set K}
    (c : LogCoordinates R πR) (hr : c.r = 0)
    (x : Fin c.r ⊕ Fin c.c ⊕ Fin c.d → K) (hx : ∀ u, x u ∈ R)
    (D : Fin c.r ⊕ Fin c.c ⊕ Fin c.d → Derivation S K K) (hD : ∀ l f, f ∈ R → D l f ∈ R)
    (hB : IsUnitIn R (Matrix.det (Matrix.of fun u l => D l (x u)))) :
    IsUnitIn R (Matrix.det (Matrix.of fun i l => D l (Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W) i))) := by
  classical
  have hp1 : 1 < ringExpChar K := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]; exact Desingularization.LogResolution.FFiniteCharPos.pos
  have : CharP K (ringExpChar K) := (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K hp1).2
  have : IsEmpty (Fin c.r) := by rw [hr]; infer_instance
  have hQ : {f : K | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, c.e i ^ a i : Kˣ) : K)} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, _, ha, _⟩
    exact ha (funext fun i => isEmptyElim i)
  have hN : ∀ f, f ∈ nonUnitsIn R ↔ f ∈ Submodule.span R (Set.range c.y) := by
    intro f; rw [c.maxl, hQ, Set.empty_union]; rfl
  have hyR : ∀ j, c.y j ∈ R := fun j => ((hN _).mpr (Submodule.subset_span ⟨j, rfl⟩)).1
  have hWR : ∀ t, c.W t ∈ R := c.res.1
  set z : Fin c.r ⊕ Fin c.c ⊕ Fin c.d → K := Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W) with hz
  have hzR : ∀ i, z i ∈ R := by
    rintro (i | j | t)
    · exact isEmptyElim i
    · exact hyR j
    · exact hWR t
  let I : Ideal R := (Submodule.span R (Set.range c.y)).comap (Algebra.linearMap R K)
  have hI : ∀ a : R, a ∈ I ↔ (a : K) ∈ Submodule.span R (Set.range c.y) := fun a => Iff.rfl
  have hnot1 : (1 : R) ∉ I := fun h => ((hN 1).mpr ((hI 1).mp h)).2 (isUnitIn_one R)
  choose cf hcf hcN using fun u => c.res.2.1 (x u) (hx u)
  choose ρ hρ using fun u => (Submodule.mem_span_range_iff_exists_fun R).mp ((hN _).mp (hcN u))
  have hL := fun u => DerivationExpansion.hasDerivationExpansion_sum_monomial_mul_pow_char (S := S) (p := ringExpChar K) hWR Finset.univ
    (fun β i => (β i : ℕ)) (cf u) (hcf u)
  choose _ g hg hgD using hL
  have key : ∀ u l, D l (x u) - (∑ j, (ρ u j : K) * D l (c.y j) + ∑ t, g u t * D l (c.W t)) =
      ∑ j, D l (ρ u j) * c.y j := by
    intro u l
    have ex : x u = (∑ β, (∏ i, c.W i ^ (β i : ℕ)) * cf u β ^ ringExpChar K) + ∑ j, (ρ u j : K) * c.y j := by
      have := hρ u
      simp only [Subalgebra.smul_def, smul_eq_mul] at this
      rw [this]; ring
    have e2 : D l (∑ j, (ρ u j : K) * c.y j) = ∑ j, ((ρ u j : K) * D l (c.y j) + D l (ρ u j) * c.y j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(D l).leibniz, smul_eq_mul, smul_eq_mul]
      ring
    rw [ex, map_add, hgD u (D l), e2, Finset.sum_add_distrib]
    ring
  let Mr : Matrix (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) R :=
    Matrix.of fun i l => (⟨D l (z i), hD l _ (hzR i)⟩ : R)
  let Br : Matrix (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) R :=
    Matrix.of fun u l => (⟨D l (x u), hD l _ (hx u)⟩ : R)
  let gr : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) → Fin c.d → R := fun u t => ⟨g u t, hg u t⟩
  let Pr : Matrix (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) R := Matrix.of fun u i =>
    Sum.elim (fun _ : Fin c.r => (0 : R)) (Sum.elim (fun j => ρ u j) (fun t => gr u t)) i
  have hcong : ∀ u l, Br u l - (Pr * Mr) u l ∈ I := by
    intro u l
    rw [hI]
    have hval : ((Br u l - (Pr * Mr) u l : R) : K) = ∑ j, D l (ρ u j) * c.y j := by
      rw [← key u l]
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Pr, Mr, Br, gr, z]
    rw [hval]
    refine Submodule.sum_mem _ fun j _ => ?_
    have := Submodule.smul_mem _ (⟨D l (ρ u j), hD l _ (ρ u j).2⟩ : R)
      (Submodule.subset_span ⟨j, rfl⟩ : c.y j ∈ Submodule.span R (Set.range c.y))
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  let φ := Ideal.Quotient.mk I
  have hmat : φ.mapMatrix Br = φ.mapMatrix (Pr * Mr) := by
    ext u l
    exact Ideal.Quotient.eq.mpr (hcong u l)
  have hdet := congrArg Matrix.det hmat
  rw [← RingHom.map_det, ← RingHom.map_det, Matrix.det_mul, map_mul] at hdet
  have hBr : IsUnit Br.det := by
    apply isUnit_of_isUnitIn
    have := RingHom.map_det (algebraMap R K) Br
    rw [show ((Br.det : R) : K) = algebraMap R K Br.det from rfl, this]
    convert hB using 2
    ext u l; rfl
  have hMK : Matrix.det (Matrix.of fun i l => D l (z i)) = ((Mr.det : R) : K) := by
    have := RingHom.map_det (algebraMap R K) Mr
    rw [show ((Mr.det : R) : K) = algebraMap R K Mr.det from rfl, this]
    congr 1
  rw [hMK]
  by_contra hne
  have hmem : Mr.det ∈ I := (hI _).mpr ((hN _).mp ⟨Mr.det.2, hne⟩)
  have h0 : φ Mr.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [h0, mul_zero] at hdet
  have hmem2 := Ideal.Quotient.eq_zero_iff_mem.mp hdet
  exact hnot1 (by rw [Ideal.eq_top_of_isUnit_mem I hmem2 hBr]; exact Submodule.mem_top)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LogCoordinateJacobian
