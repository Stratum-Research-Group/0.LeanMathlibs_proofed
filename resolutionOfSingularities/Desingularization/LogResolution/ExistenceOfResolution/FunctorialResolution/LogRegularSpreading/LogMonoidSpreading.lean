import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.GenerizationDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.LogMonoidSpreading
section

universe u

variable {A : Type u} [CommRing A] (g : A)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.exists_logMonoid_spread {P : Ideal A} [P.IsPrime] (R0 : Type u) [CommRing R0] [Algebra A R0] [IsLocalization.AtPrime R0 P]
    (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsLogRegularRing R0 (algebraMap A R0 g)) :
    ∃ (r : ℕ) (m : Fin r → R0) (α σ β σ' τ : Fin r → A) (n : Fin r → ℕ),
      (∀ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid (algebraMap A R0 g), ∃ (k : Fin r → ℕ) (v : R0ˣ), a = v * ∏ i, m i ^ k i) ∧
      (∀ i, m i * algebraMap A R0 (σ i) = algebraMap A R0 (α i)) ∧
      (∀ i, σ i ∉ P ∧ σ' i ∉ P ∧ τ i ∉ P) ∧
      (∀ i, τ i * (α i * β i) = τ i * (σ i * σ' i * g ^ n i)) := by
  obtain ⟨r, m, hmL, hgen⟩ := h0.2.2.1
  have hmL' : ∀ i, ∃ (n : ℕ) (c : R0), (algebraMap A R0 g) ^ n = m i * c := fun i => by
    obtain ⟨n, c, hc⟩ := hmL i
    exact ⟨n, c, hc⟩
  choose n b hb using hmL'
  have hsm : ∀ z : R0, ∃ (x : A) (s : P.primeCompl), IsLocalization.mk' R0 x s = z := fun z => by
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.mk'_surjective P.primeCompl z
    exact ⟨x, s, hx⟩
  choose α σ hα using fun i => hsm (m i)
  choose β σ' hβ using fun i => hsm (b i)
  have hmσ : ∀ i, m i * algebraMap A R0 (σ i) = algebraMap A R0 (α i) := fun i => by
    rw [← hα i, IsLocalization.mk'_spec]
  have hbσ : ∀ i, b i * algebraMap A R0 (σ' i) = algebraMap A R0 (β i) := fun i => by
    rw [← hβ i, IsLocalization.mk'_spec]
  have hrel : ∀ i, ∃ c : P.primeCompl, (c : A) * (α i * β i) = c * (σ i * σ' i * g ^ n i) :=
    fun i => by
      rw [← IsLocalization.eq_iff_exists P.primeCompl R0]
      simp only [map_mul, map_pow, ← hmσ i, ← hbσ i, hb i]
      ring
  choose τ hτ using hrel
  exact ⟨r, m, α, fun i => σ i, β, fun i => σ' i, fun i => τ i, n, hgen, hmσ,
    fun i => ⟨(σ i).2, (σ' i).2, (τ i).2⟩, hτ⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.exists_avoiding_minimalPrimes [IsNoetherianRing A] (P : Ideal A) [hP : P.IsPrime] :
    ∃ s2 : A, s2 ∉ P ∧ ∀ Q ∈ (Ideal.span {g}).minimalPrimes, ¬ Q ≤ P → ∃ t ∈ Q, t ∣ s2 := by
  classical
  have hF := (Ideal.span {g}).finite_minimalPrimes_of_isNoetherianRing A
  have hex : ∀ Q : Ideal A, ∃ t : A, t ∉ P ∧ (¬ Q ≤ P → t ∈ Q) := by
    intro Q
    by_cases hQ : Q ≤ P
    · exact ⟨1, fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h1), fun h => (h hQ).elim⟩
    · obtain ⟨t, htQ, htP⟩ := SetLike.not_le_iff_exists.mp hQ
      exact ⟨t, htP, fun _ => htQ⟩
  choose t htP htQ using hex
  exact ⟨∏ Q ∈ hF.toFinset, t Q, Submonoid.prod_mem P.primeCompl fun Q _ => htP Q,
    fun Q hQ hQP => ⟨t Q, htQ Q hQP, Finset.dvd_prod_of_mem _ (hF.mem_toFinset.mpr hQ)⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.LogMonoidSpreading
