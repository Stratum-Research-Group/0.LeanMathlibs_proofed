import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.MonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.RegularSystems
open IsLocalRing

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.linearIndependent_cotangent_of_span {R : Type*} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (y : Fin m → R)
    (hy : ∀ i, y i ∈ maximalIdeal R) (hspan : Ideal.span (Set.range y) = maximalIdeal R)
    (hdim : ringKrullDim R = m) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨y i, hy i⟩) := by
  classical
  have hfr : Module.finrank (ResidueField R) (CotangentSpace R) = m := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).1 inferInstance
    rw [hdim] at h
    exact_mod_cast h
  have hsp : Submodule.span R (Set.range fun i => (⟨y i, hy i⟩ : maximalIdeal R)) = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hspan
  have htop := (CotangentSpace.span_image_eq_top_iff (R := R)).2 hsp
  rw [← Set.range_comp] at htop
  exact linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge (by simp [hfr])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.ne_zero_of_regular_system {R : Type*} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (y : Fin m → R)
    (hy : ∀ i, y i ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨y i, hy i⟩)) (i : Fin m) :
    y i ≠ 0 := by
  intro h0
  apply _root_.IsRegularLocalRing.notMem_maximalIdeal_sq y hy hli i
  rw [h0]
  exact Ideal.zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.prime_of_regular_system {R : Type*} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (y : Fin m → R)
    (hy : ∀ i, y i ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨y i, hy i⟩)) (i : Fin m) :
    Prime (y i) :=
  (Ideal.span_singleton_prime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.ne_zero_of_regular_system y hy hli i)).1 (_root_.IsRegularLocalRing.isPrime_span_singleton y hy hli i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.not_dvd_of_regular_system {R : Type*} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (y : Fin m → R)
    (hy : ∀ i, y i ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨y i, hy i⟩))
    {i j : Fin m} (hij : i ≠ j) : ¬ y i ∣ y j := fun hd =>
  _root_.IsRegularLocalRing.notMem_span_singleton y hy hli hij (Ideal.mem_span_singleton.2 hd)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.germ_local_chart {A Rl : Type*} [CommRing A] [CommRing Rl] [Algebra A Rl] (q : Ideal A) [q.IsPrime]
    [IsLocalization.AtPrime Rl q] [IsRegularLocalRing Rl] {m : ℕ} (x : Fin m → A) (f : A) {ι : Type*}
    (Bq : ι → Set (PrimeSpectrum A)) (σ : {n // (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈ Bq n} → Fin m)
    (hx : ∀ i, x i ∈ q) (hspan : Ideal.span (Set.range fun i => algebraMap A Rl (x i)) = maximalIdeal Rl)
    (hdim : ringKrullDim Rl = m) (hf : f ∈ nonZeroDivisors A)
    (hcol : ∀ (n : {n // (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈ Bq n}) (q' : PrimeSpectrum A), q'.asIdeal ≤ q →
      (q' ∈ Bq n.1 ↔ x (σ n) ∈ q'.asIdeal))
    (hcl : ∀ n (q' : PrimeSpectrum A), q'.asIdeal ≤ q → q' ∈ Bq n → (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈ Bq n)
    (hBZ : ∀ n (q' : PrimeSpectrum A), q' ∈ Bq n → f ∈ q'.asIdeal)
    (hZB : ∀ q' : PrimeSpectrum A, q'.asIdeal ≤ q → f ∈ q'.asIdeal → ∃ n, q' ∈ Bq n) :
    ∃ (hy : ∀ i, algebraMap A Rl (x i) ∈ maximalIdeal Rl),
      LinearIndependent (ResidueField Rl) (fun i => (maximalIdeal Rl).toCotangent ⟨_, hy i⟩) ∧
      (∀ i, Prime (algebraMap A Rl (x i))) ∧ (∀ i j, i ≠ j → ¬ algebraMap A Rl (x i) ∣ algebraMap A Rl (x j)) ∧
      ∃ (u : Rlˣ) (α : Fin m → ℕ), (∀ n, α (σ n) ≠ 0) ∧ algebraMap A Rl f = u * ∏ i, algebraMap A Rl (x i) ^ α i := by
  classical
  set y : Fin m → Rl := fun i => algebraMap A Rl (x i) with hydef
  have hmax : q.map (algebraMap A Rl) = maximalIdeal Rl := IsLocalization.AtPrime.map_eq_maximalIdeal q Rl
  have hy : ∀ i, y i ∈ maximalIdeal Rl := fun i => hmax ▸ Ideal.mem_map_of_mem _ (hx i)
  have hli := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.linearIndependent_cotangent_of_span y hy hspan hdim
  have hpr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.prime_of_regular_system y hy hli
  have hnd : ∀ i j, i ≠ j → ¬ y i ∣ y j := fun i j h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.not_dvd_of_regular_system y hy hli h
  refine ⟨hy, hli, hpr, hnd, ?_⟩
  have hcomap : ∀ P : Ideal Rl, P.IsPrime → P.comap (algebraMap A Rl) ≤ q := by
    intro P hP
    have hle : P ≤ maximalIdeal Rl := IsLocalRing.le_maximalIdeal hP.ne_top
    calc P.comap (algebraMap A Rl) ≤ (maximalIdeal Rl).comap (algebraMap A Rl) := Ideal.comap_mono hle
      _ = q := IsLocalization.AtPrime.under_maximalIdeal Rl q
  have hg0 : algebraMap A Rl f ≠ 0 := by
    intro h0
    obtain ⟨⟨s, hs⟩, hsf⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl Rl f).1 h0
    have : s = 0 := (mem_nonZeroDivisors_iff.1 hf).2 s (by simpa [mul_comm] using hsf)
    exact hs (this ▸ q.zero_mem)
  obtain ⟨u, α, hαT, hfα⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.eq_unit_mul_prod_pow y (Set.range σ) (fun i => (Ideal.span_singleton_prime (hpr i).ne_zero).2 (hpr i))
    (fun i => (hpr i).ne_zero) _ hg0 (by
      intro P hP hgP
      let q' : PrimeSpectrum A := ⟨P.comap (algebraMap A Rl), Ideal.comap_isPrime _ _⟩
      obtain ⟨n, hn⟩ := hZB q' (hcomap P hP) hgP
      have hqn := hcl n q' (hcomap P hP) hn
      exact ⟨σ ⟨n, hqn⟩, ⟨_, rfl⟩, (hcol ⟨n, hqn⟩ q' (hcomap P hP)).1 hn⟩)
  refine ⟨u, α, fun n => ?_, hfα⟩
  intro hα0
  set P : Ideal Rl := Ideal.span {y (σ n)}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (hpr _).ne_zero).2 (hpr _)
  let q' : PrimeSpectrum A := ⟨P.comap (algebraMap A Rl), Ideal.comap_isPrime _ _⟩
  have hxq' : x (σ n) ∈ q'.asIdeal := Ideal.mem_span_singleton_self (y (σ n))
  have hq'B := (hcol n q' (hcomap P hP)).2 hxq'
  have hfq' := hBZ n.1 q' hq'B
  have hdvd : y (σ n) ∣ ∏ i, y i ^ α i := by
    have h1 : y (σ n) ∣ algebraMap A Rl f := Ideal.mem_span_singleton.1 hfq'
    rw [hfα] at h1
    exact (Units.dvd_mul_left).1 h1
  obtain ⟨j, -, hj⟩ := ((hpr (σ n)).dvd_finsetProd_iff _).1 hdvd
  by_cases hαj : α j = 0
  · rw [hαj, pow_zero] at hj
    exact (hpr (σ n)).not_unit (isUnit_of_dvd_one hj)
  · have hj' := (hpr (σ n)).dvd_of_dvd_pow hj
    by_cases hjn : σ n = j
    · exact hαj (hjn ▸ hα0)
    · exact hnd _ _ hjn hj'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.RegularSystems
