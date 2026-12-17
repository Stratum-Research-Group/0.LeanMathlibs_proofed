import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CompletedLocalizationChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.CompletedChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

section
variable {p n : ℕ} {S T : Type*} [CommRing S] [CommRing T] {C : StrictLogChart p n S} {h : S} {ι : S →+* T}

theorem eq_zero_of_natCast_mul_eq_zero (hL : IsCompletedLocalization C h T ι) [IsNoetherianRing T] (c : T) (hc : (p : T) * c = 0) : c = 0 := by
  haveI := C.noeth
  have hS : IsSMulRegular S (p : S) := C.fpair.1
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul C.completionIdeal (Ideal.span {(p : S)} : Submodule S S)
  have key : ∀ m, c ∈ adicIdeal C ι ^ m := by
    intro m
    obtain ⟨s, j, hs⟩ := hL.surj (m + k) c
    have h1 : ι ((p : S) * s) ∈ adicIdeal C ι ^ (m + k) := by
      have e : ι ((p : S) * s) = -((p : T) * (c * ι h ^ j - ι s)) := by
        rw [map_mul, map_natCast]; linear_combination (ι h ^ j) * hc
      rw [e]; exact neg_mem (Ideal.mul_mem_left _ _ hs)
    obtain ⟨i, hi⟩ := hL.inj _ _ h1
    have h2 : h ^ i * ((p : S) * s) ∈ (C.completionIdeal ^ (m + k) • ⊤ ⊓ Ideal.span {(p : S)} : Submodule S S) := by
      refine ⟨?_, ?_⟩
      · show h ^ i * ((p : S) * s) ∈ C.completionIdeal ^ (m + k) • (⊤ : Submodule S S)
        rw [smul_eq_mul, Ideal.mul_top]; exact hi
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    rw [hk (m + k) (by omega), Nat.add_sub_cancel] at h2
    have h3 : h ^ i * ((p : S) * s) ∈ C.completionIdeal ^ m * Ideal.span {(p : S)} := by
      have := Submodule.smul_mono (le_refl (C.completionIdeal ^ m)) (inf_le_right : C.completionIdeal ^ k • ⊤ ⊓ Ideal.span {(p : S)} ≤ _) h2
      rwa [smul_eq_mul] at this
    obtain ⟨u, hu, hup⟩ := Ideal.mem_mul_span_singleton.mp h3
    have hsu : h ^ i * s = u := by
      apply hS
      show (p : S) * (h ^ i * s) = (p : S) * u
      rw [mul_comm (p : S) u, hup]; ring
    have h4 : ι h ^ i * ι s ∈ adicIdeal C ι ^ m := by
      rw [← map_pow, ← map_mul, hsu]; exact map_mem_adicIdeal_pow hu
    have h5 := mem_of_isUnit_mul (hL.unit.pow i) h4
    have h6 : ι h ^ j * c ∈ adicIdeal C ι ^ m := by
      have e : ι h ^ j * c = (c * ι h ^ j - ι s) + ι s := by ring
      rw [e]; exact Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega) hs) h5
    exact mem_of_isUnit_mul (hL.unit.pow j) h6
  have := mem_of_forall_mem_sup_adicIdeal_pow hL ⊥ c (fun m => Submodule.mem_sup_right (key m))
  exact (Submodule.mem_bot T).mp this

theorem isSMulRegular_natCast (hL : IsCompletedLocalization C h T ι) [IsNoetherianRing T] : IsSMulRegular T (p : T) := by
  intro a b hab
  change (p : T) * a = (p : T) * b at hab
  have : (p : T) * (a - b) = 0 := by rw [mul_sub, hab, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_natCast_mul_eq_zero hL _ this)

theorem isAdicComplete_span_natCast (hL : IsCompletedLocalization C h T ι) [IsNoetherianRing T] : IsAdicComplete (Ideal.span {(p : T)}) T := by
  haveI := hL.complete
  have hpow : ∀ n, Ideal.span {(p : T)} ^ n ≤ adicIdeal C ι ^ n := fun n => Ideal.pow_right_mono span_natCast_le_adicIdeal n
  have H : IsHausdorff (Ideal.span {(p : T)}) T := ⟨fun x hx => by
    have : x ∈ (⊥ : Ideal T) := mem_of_forall_mem_sup_adicIdeal_pow hL ⊥ x (fun m => Submodule.mem_sup_right (hpow m (by
      have := hx m; rwa [SModEq.zero, smul_eq_mul, Ideal.mul_top] at this)))
    exact (Submodule.mem_bot T).mp this⟩
  have P : IsPrecomplete (Ideal.span {(p : T)}) T := ⟨fun f hf => by
    have hf' : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD (adicIdeal C ι ^ m • ⊤ : Submodule T T)] := by
      intro m n hmn
      have := hf hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this ⊢
      exact hpow m this
    obtain ⟨L, hL'⟩ := IsPrecomplete.prec inferInstance hf'
    refine ⟨L, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    refine mem_of_forall_mem_sup_adicIdeal_pow hL _ _ (fun M => ?_)
    have h1 := hf (le_max_left n M)
    have h2 := hL' (max n M)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1 h2
    have e : f n - L = (f n - f (max n M)) + (f (max n M) - L) := by ring
    rw [e]
    exact Submodule.add_mem_sup h1 (Ideal.pow_le_pow_right (le_max_right n M) h2)⟩
  exact {}

theorem coeff_mem_span_monomial_pow_of_sum_mem (hp : p.Prime) (C : StrictLogChart p n S) (m : ℕ) (c : (Fin n → Fin p) → S)
    (hc : ∑ α, c α ^ p * NilpotentLifting.monomial C.coord α ∈ Ideal.span {(p : S), C.monomial ^ (p * m)}) :
    ∀ α, c α ∈ Ideal.span {(p : S), C.monomial ^ m} := by
  have pb := C.fpair.2.2
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hc
  obtain ⟨b, hb, -⟩ := pb (Ideal.Quotient.mk (Ideal.span {(p : S)}) v)
  have hp0 : Ideal.Quotient.mk (Ideal.span {(p : S)}) (p : S) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have e1 : Ideal.Quotient.mk (Ideal.span {(p : S)}) (∑ α, c α ^ p * NilpotentLifting.monomial C.coord α) =
      ∑ α, (Ideal.Quotient.mk (Ideal.span {(p : S)}) (c α)) ^ p *
        NilpotentLifting.monomial (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.coord i)) α := by
    simp only [map_sum, map_mul, map_pow, monomial_map]
  have e2 : Ideal.Quotient.mk (Ideal.span {(p : S)}) (∑ α, c α ^ p * NilpotentLifting.monomial C.coord α) =
      ∑ α, (b α * Ideal.Quotient.mk (Ideal.span {(p : S)}) C.monomial ^ m) ^ p *
        NilpotentLifting.monomial (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.coord i)) α := by
    calc Ideal.Quotient.mk (Ideal.span {(p : S)}) (∑ α, c α ^ p * NilpotentLifting.monomial C.coord α)
        = Ideal.Quotient.mk (Ideal.span {(p : S)}) v *
            Ideal.Quotient.mk (Ideal.span {(p : S)}) C.monomial ^ (p * m) := by
          rw [← huv, map_add, map_mul, map_mul, hp0, mul_zero, zero_add, map_pow]
      _ = (∑ α, b α ^ p * NilpotentLifting.monomial (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.coord i)) α) *
            Ideal.Quotient.mk (Ideal.span {(p : S)}) C.monomial ^ (p * m) := by rw [hb]; rfl
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [mul_pow, ← pow_mul]; ring
  have heq := (pb (Ideal.Quotient.mk (Ideal.span {(p : S)}) (∑ α, c α ^ p * NilpotentLifting.monomial C.coord α))).unique
    (y₁ := fun α => Ideal.Quotient.mk (Ideal.span {(p : S)}) (c α))
    (y₂ := fun α => b α * Ideal.Quotient.mk (Ideal.span {(p : S)}) C.monomial ^ m) e1 e2
  intro α
  have hα : Ideal.Quotient.mk (Ideal.span {(p : S)}) (c α) = b α * Ideal.Quotient.mk (Ideal.span {(p : S)}) C.monomial ^ m :=
    congrFun heq α
  obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (b α)
  have hmem : c α - b' * C.monomial ^ m ∈ Ideal.span {(p : S)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, hb']
    rw [hα, sub_self]
  have e3 : c α = (c α - b' * C.monomial ^ m) + b' * C.monomial ^ m := by ring
  rw [e3]
  exact Ideal.add_mem _ (Ideal.span_mono (by simp) hmem)
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

theorem exists_pow_mul_mem_span_of_map_mem (hL : IsCompletedLocalization C h T ι) (M : ℕ) (s : S)
    (hs : ι s ∈ Ideal.span {(p : T), ι C.monomial ^ M}) : ∃ i, h ^ i * s ∈ Ideal.span {(p : S), C.monomial ^ M} := by
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hs
  obtain ⟨su, ju, hu⟩ := hL.surj M u
  obtain ⟨sv, jv, hv⟩ := hL.surj M v
  have h1 : ι (h ^ (ju + jv) * s - (h ^ jv * su * p + h ^ ju * sv * C.monomial ^ M)) ∈ adicIdeal C ι ^ M := by
    have e : ι (h ^ (ju + jv) * s - (h ^ jv * su * p + h ^ ju * sv * C.monomial ^ M)) =
        (ι h ^ jv * (p : T)) * (u * ι h ^ ju - ι su) + (ι h ^ ju * ι C.monomial ^ M) * (v * ι h ^ jv - ι sv) := by
      simp only [map_sub, map_add, map_mul, map_pow, map_natCast]
      rw [← huv]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ hv)
  obtain ⟨i, hi⟩ := hL.inj M _ h1
  have hcc : C.completionIdeal ^ M ≤ Ideal.span {(p : S), C.monomial ^ M} := span_pair_pow_le_span_pair_pow _ _ M
  refine ⟨i + (ju + jv), ?_⟩
  have e : h ^ (i + (ju + jv)) * s = h ^ i * (h ^ (ju + jv) * s - (h ^ jv * su * p + h ^ ju * sv * C.monomial ^ M)) +
      h ^ i * (h ^ jv * su * p + h ^ ju * sv * C.monomial ^ M) := by ring
  rw [e]
  exact Ideal.add_mem _ (hcc hi) (Ideal.mul_mem_left _ _ (Ideal.mem_span_pair.mpr ⟨h ^ jv * su, h ^ ju * sv, rfl⟩))

theorem coeff_mem_span_map_monomial_pow_of_sum_mem (hp : p.Prime) (hL : IsCompletedLocalization C h T ι) (m : ℕ) (c : (Fin n → Fin p) → T)
    (hc : ∑ α, c α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α ∈ Ideal.span {(p : T), ι C.monomial ^ (p * m)}) :
    ∀ α, c α ∈ Ideal.span {(p : T), ι C.monomial ^ m} := by
  have hs : ∀ α, ∃ (s : S) (k : ℕ), c α * ι h ^ k - ι s ∈ adicIdeal C ι ^ (p * m) := fun α => hL.surj _ _
  choose s k hsk using hs
  have hkK : ∀ α, k α ≤ ∑ β, k β := fun α => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)
  let s' : (Fin n → Fin p) → S := fun α => h ^ (∑ β, k β - k α) * s α
  have hs' : ∀ α, c α * ι h ^ (∑ β, k β) - ι (s' α) ∈ adicIdeal C ι ^ (p * m) := by
    intro α
    have e0 : ι h ^ (∑ β, k β) = ι h ^ (∑ β, k β - k α) * ι h ^ k α := by
      rw [← pow_add, Nat.sub_add_cancel (hkK α)]
    have e : c α * ι h ^ (∑ β, k β) - ι (s' α) = ι h ^ (∑ β, k β - k α) * (c α * ι h ^ k α - ι (s α)) := by
      simp only [s', map_mul, map_pow]; rw [e0]; ring
    rw [e]; exact Ideal.mul_mem_left _ _ (hsk α)
  have hle : adicIdeal C ι ^ (p * m) ≤ Ideal.span {(p : T), ι C.monomial ^ (p * m)} := adicIdeal_pow_le_span_monomial_pow _
  have hsum : ι (∑ α, s' α ^ p * NilpotentLifting.monomial C.coord α) ∈ Ideal.span {(p : T), ι C.monomial ^ (p * m)} := by
    have e : ι (∑ α, s' α ^ p * NilpotentLifting.monomial C.coord α) =
        ι h ^ (p * ∑ β, k β) * (∑ α, c α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α) -
        ∑ α, ((c α * ι h ^ (∑ β, k β)) ^ p - ι (s' α) ^ p) * NilpotentLifting.monomial (fun i => ι (C.coord i)) α := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_mul, map_pow, ← monomial_map]
      ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hc)
      (Ideal.sum_mem _ fun α _ => Ideal.mul_mem_right _ _ (hle (pow_sub_pow_mem_of_sub_mem (hs' α) p)))
  obtain ⟨i, hi⟩ := exists_pow_mul_mem_span_of_map_mem hL (p * m) _ hsum
  have hi' : ∑ α, (h ^ i * s' α) ^ p * NilpotentLifting.monomial C.coord α ∈ Ideal.span {(p : S), C.monomial ^ (p * m)} := by
    have e : ∑ α, (h ^ i * s' α) ^ p * NilpotentLifting.monomial C.coord α =
        (h ^ i) ^ (p - 1) * (h ^ i * ∑ α, s' α ^ p * NilpotentLifting.monomial C.coord α) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [mul_pow, ← pow_sub_one_mul hp.ne_zero (h ^ i)]; ring
    rw [e]; exact Ideal.mul_mem_left _ _ hi
  have hS := coeff_mem_span_monomial_pow_of_sum_mem hp C m _ hi'
  intro α
  have h3 : ι (h ^ i * s' α) ∈ Ideal.span {(p : T), ι C.monomial ^ m} := by
    have := map_mem_span_pair (ι := ι) (hS α); rwa [map_natCast, map_pow] at this
  rw [map_mul, map_pow] at h3
  have h4 := mem_of_isUnit_mul (hL.unit.pow i) h3
  have h5 : ι h ^ (∑ β, k β) * c α ∈ Ideal.span {(p : T), ι C.monomial ^ m} := by
    have e : ι h ^ (∑ β, k β) * c α = (c α * ι h ^ (∑ β, k β) - ι (s' α)) + ι (s' α) := by ring
    rw [e]
    refine Ideal.add_mem _ ((adicIdeal_pow_le_span_monomial_pow m) (Ideal.pow_le_pow_right ?_ (hs' α))) h4
    have := hp.pos; nlinarith
  exact mem_of_isUnit_mul (hL.unit.pow _) h5

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.CompletedChartLocalization
