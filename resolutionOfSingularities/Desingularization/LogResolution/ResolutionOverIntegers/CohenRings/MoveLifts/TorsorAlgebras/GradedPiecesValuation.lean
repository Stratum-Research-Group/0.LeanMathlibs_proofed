import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

theorem eq_zero_of_mem_piece_of_mem_iSup_piece_ne {D : Fin j → ℤ} {x : K} (hx : x ∈ G.pc D) (hx' : x ∈ ⨆ (l) (_ : l ≠ D), G.pc l) :
    x = 0 := by
  have h := (iSupIndep_def.1 G.indep D)
  exact (Submodule.disjoint_def.1 h) x hx hx'

theorem eq_of_mem_piece_of_ne_zero {x : K} (h0 : x ≠ 0) {l l' : Fin j → ℤ} (h : x ∈ G.pc l) (h' : x ∈ G.pc l') : l = l' := by
  by_contra hne
  apply h0
  refine eq_zero_of_mem_piece_of_mem_iSup_piece_ne G h' ?_
  exact (le_iSup₂ (f := fun (m : Fin j → ℤ) (_ : m ≠ l') => G.pc m) l hne) h

theorem exists_finsupp_sum_piece_of_mem {A : Subalgebra k K} (hA : G.IsHomogeneous A) {a : K} (ha : a ∈ A) :
    ∃ f : (Fin j → ℤ) →₀ K, (∀ l, f l ∈ G.pc l ∧ f l ∈ A) ∧ (f.sum fun _ x => x) = a := by
  obtain ⟨f, hf, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ a).1 (hA ha)
  exact ⟨f, fun l => ⟨(Submodule.mem_inf.1 (hf l)).1, (Submodule.mem_inf.1 (hf l)).2⟩, e⟩

theorem mem_iSup_piece_ne_of_mem_piece {D : Fin j → ℤ} {x : K} {l : Fin j → ℤ} (hl : l ≠ D) (hx : x ∈ G.pc l) :
    x ∈ ⨆ (l) (_ : l ≠ D), G.pc l :=
  (le_iSup₂ (f := fun (m : Fin j → ℤ) (_ : m ≠ D) => G.pc m) l hl) hx

theorem exists_homogeneous_coeffs_of_eq_sum {ι : Type*} (s : Finset ι) {A : Subalgebra k K} (hA : G.IsHomogeneous A) (y : ι → K) (e : ι → Fin j → ℤ)
    (hy : ∀ i ∈ s, y i ∈ G.pc (e i)) (c : ι → K) (hc : ∀ i ∈ s, c i ∈ A) {D : Fin j → ℤ} {h : K}
    (hh : h ∈ G.pc D) (hrel : h = ∑ i ∈ s, c i * y i) :
    ∃ c' : ι → K, (∀ i, c' i ∈ A ∧ c' i ∈ G.pc (D - e i)) ∧ h = ∑ i ∈ s, c' i * y i := by
  classical
  have hdec : ∀ i, ∃ f : (Fin j → ℤ) →₀ K, (∀ l, f l ∈ G.pc l ∧ f l ∈ A) ∧
      (i ∈ s → (f.sum fun _ x => x) = c i) := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨f, hf, e⟩ := exists_finsupp_sum_piece_of_mem G hA (hc i hi)
      exact ⟨f, hf, fun _ => e⟩
    · exact ⟨0, fun l => by simp [zero_mem], fun h => absurd h hi⟩
  choose f hf hfs using hdec
  refine ⟨fun i => f i (D - e i), fun i => ⟨(hf i (D - e i)).2, (hf i (D - e i)).1⟩, ?_⟩
  have key : h - ∑ i ∈ s, f i (D - e i) * y i = ∑ i ∈ s, ∑ l ∈ (f i).support.erase (D - e i), f i l * y i := by
    rw [hrel, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← hfs i hi, Finsupp.sum, ← Finset.sum_mul, ← sub_mul]
    congr 1
    by_cases hm : D - e i ∈ (f i).support
    · rw [← Finset.add_sum_erase _ _ hm]; ring
    · rw [Finsupp.notMem_support_iff.1 hm, Finset.erase_eq_of_notMem hm, sub_zero]
  have h1 : h - ∑ i ∈ s, f i (D - e i) * y i ∈ G.pc D := by
    refine Submodule.sub_mem _ hh (Submodule.sum_mem _ (fun i hi => ?_))
    have := G.mul _ _ _ _ (hf i (D - e i)).1 (hy i hi)
    rwa [sub_add_cancel] at this
  have h2 : h - ∑ i ∈ s, f i (D - e i) * y i ∈ ⨆ (l) (_ : l ≠ D), G.pc l := by
    rw [key]
    refine Submodule.sum_mem _ (fun i hi => Submodule.sum_mem _ (fun l hl => ?_))
    have hl' : l ≠ D - e i := (Finset.mem_erase.1 hl).1
    refine mem_iSup_piece_ne_of_mem_piece G (l := l + e i) ?_ (G.mul _ _ _ _ (hf i l).1 (hy i hi))
    intro h'; apply hl'; rw [← h']; abel
  have := eq_zero_of_mem_piece_of_mem_iSup_piece_ne G h1 h2
  exact (sub_eq_zero.1 this)

theorem eq_apply_add_mul_apply_of_eq_sum_add_mul_sum (fu fv : (Fin j → ℤ) →₀ K) (hu : ∀ l, fu l ∈ G.pc l) (hv : ∀ l, fv l ∈ G.pc l) {y : K}
    {dy E : Fin j → ℤ} (hy : y ∈ G.pc dy) {h : K} (hh : h ∈ G.pc E)
    (hrel : h = (fu.sum fun _ x => x) + y * (fv.sum fun _ x => x)) : h = fu E + y * fv (E - dy) := by
  classical
  have split : ∀ (f : (Fin j → ℤ) →₀ K) (a : Fin j → ℤ),
      (f.sum fun _ x => x) = f a + ∑ l ∈ f.support.erase a, f l := fun f a => by
    rw [Finsupp.sum]
    by_cases hm : a ∈ f.support
    · rw [← Finset.add_sum_erase _ _ hm]
    · rw [Finsupp.notMem_support_iff.1 hm, Finset.erase_eq_of_notMem hm, zero_add]
  have key : h - (fu E + y * fv (E - dy)) =
      ∑ l ∈ fu.support.erase E, fu l + ∑ l ∈ fv.support.erase (E - dy), y * fv l := by
    rw [hrel, split fu E, split fv (E - dy), ← Finset.mul_sum]; ring
  have h1 : h - (fu E + y * fv (E - dy)) ∈ G.pc E := by
    refine Submodule.sub_mem _ hh (Submodule.add_mem _ (hu E) ?_)
    have := G.mul _ _ _ _ hy (hv (E - dy)); rwa [add_sub_cancel] at this
  have h2 : h - (fu E + y * fv (E - dy)) ∈ ⨆ (l) (_ : l ≠ E), G.pc l := by
    rw [key]
    refine Submodule.add_mem _ (Submodule.sum_mem _ (fun l hl => mem_iSup_piece_ne_of_mem_piece G (Finset.mem_erase.1 hl).1 (hu l)))
      (Submodule.sum_mem _ (fun l hl => ?_))
    refine mem_iSup_piece_ne_of_mem_piece G (l := dy + l) ?_ (G.mul _ _ _ _ hy (hv l))
    intro h'; apply (Finset.mem_erase.1 hl).1; rw [← h']; abel
  exact sub_eq_zero.1 (eq_zero_of_mem_piece_of_mem_iSup_piece_ne G h1 h2)

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem v_eq_one_of_isUnit {x : O} (hx : IsUnit x) : V.v x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have h1 : V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have a := V.le_one (u : O); have b := V.le_one ((u⁻¹ : Oˣ) : O)
  by_contra hne
  have hlt : V.v (u : O) < 1 := lt_of_le_of_ne a hne
  have : V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt b (zero_le') one_pos) (by rw [one_mul])
  rw [h1] at this; exact lt_irrefl _ this

theorem isUnit_of_v_eq_one {x : O} (hx : V.v x = 1) : IsUnit x :=
  isUnit_of_dvd_one (V.dvd_of_le 1 x (by rw [map_one, hx]))

theorem v_lt_one_of_not_isUnit {x : O} (hx : ¬ IsUnit x) : V.v x < 1 :=
  lt_of_le_of_ne (V.le_one x) (fun h => hx (isUnit_of_v_eq_one V h))

theorem mem_span_singleton_of_v_le {x y : O} (h : V.v x ≤ V.v y) : x ∈ Ideal.span {y} :=
  Ideal.mem_span_singleton.2 (V.dvd_of_le x y h)

theorem span_singleton_eq_of_v_eq {x y : O} (h : V.v x = V.v y) : Ideal.span {x} = Ideal.span {y} := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]; exact mem_span_singleton_of_v_le V h.le
  · rw [Ideal.span_singleton_le_iff_mem]; exact mem_span_singleton_of_v_le V h.ge

theorem v_lt_one_of_sub_mem_span {x y ϖ : O} (hy : ¬ IsUnit y) (hϖ : V.v ϖ < 1) (h : x - y ∈ Ideal.span {ϖ}) :
    V.v x < 1 := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  have e : x = c * ϖ + y := by rw [hc]; ring
  rw [e]
  refine lt_of_le_of_lt (V.v.map_add _ _) (max_lt ?_ (v_lt_one_of_not_isUnit V hy))
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' (V.le_one c)) hϖ

end

section

theorem pow_mul_sum_eq_of_partition_of_unity {R : Type*} [CommRing R] {ι : Type*} (s U : Finset ι) (i₀ : ι) (c u δ X N : ι → R)
    (ε η ηi Y : R) (n n' m e : ι → ℕ) (M K T : ℕ) (hηi : ηi * η ^ K = 1)
    (hu : ∀ i ∈ s, u i = δ i * ε ^ n i) (hN : ∀ i ∈ s, N i = ε ^ n' i * X i)
    (hX : ∀ i ∈ U, X i = δ i ^ m i * Y) (hY : δ i₀ ^ m i₀ * Y = X i₀)
    (hnon : ∀ i ∈ s, i ∉ U → u i ^ M = 0)
    (hpart : (ε * η) ^ K = ∑ i ∈ s, c i * u i ^ (m i + M))
    (he : ∀ i ∈ s, e i + n' i = n i * m i + T) :
    δ i₀ ^ m i₀ * (ηi * ∑ i ∈ s, c i * u i ^ M * N i * ε ^ e i) = ε ^ (T + K) * X i₀ := by
  have hsum : ∑ i ∈ s, c i * u i ^ M * N i * ε ^ e i = ε ^ T * Y * ∑ i ∈ s, c i * u i ^ (m i + M) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    by_cases hiU : i ∈ U
    · rw [hN i hi, hX i hiU]
      have e1 : ε ^ e i * ε ^ n' i = ε ^ (n i * m i) * ε ^ T := by rw [← pow_add, he i hi, pow_add]
      have e2 : u i ^ (m i + M) = u i ^ M * (δ i * ε ^ n i) ^ m i := by rw [hu i hi]; ring
      rw [e2, mul_pow, ← pow_mul]
      linear_combination (c i * u i ^ M * δ i ^ m i * Y) * e1
    · have h0 := hnon i hi hiU
      rw [pow_add, h0]; ring
  rw [hsum, ← hpart, ← hY]
  linear_combination (δ i₀ ^ m i₀ * ε ^ T * Y * ε ^ K) * hηi

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices
