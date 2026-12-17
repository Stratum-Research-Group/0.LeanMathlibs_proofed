import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusQuotientLift
open Finset

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

variable (p : ℕ) [hp : Fact p.Prime]

theorem existsUnique_ringHom_lift_of_isPBasis_of_isAdicComplete {R C : Type u} [CommRing R] [CommRing C] [CharP R p] [CharP C p] {ι : Type} [Fintype ι]
    [DecidableEq ι] {t : ι → R} (ht : IsPBasis p t) (N : Ideal C)
    (haus : ∀ x, (∀ k, x ∈ N ^ (p ^ k)) → x = 0)
    (cpl : ∀ f : ℕ → C, (∀ k, f (k+1) - f k ∈ N ^ (p ^ k)) → ∃ L, ∀ k, L - f k ∈ N ^ (p ^ k))
    (φ₀ : R →+* C ⧸ N) (v : ι → C) (hv : ∀ i, Ideal.Quotient.mk N (v i) = φ₀ (t i)) :
    ∃! φ : R →+* C, (Ideal.Quotient.mk N).comp φ = φ₀ ∧ ∀ i, φ (t i) = v i := by
  have hJp : ∀ k, ∀ x ∈ N ^ (p ^ k), x ^ p ∈ N ^ (p ^ (k+1)) := by
    intro k x hx; rw [pow_succ, pow_mul]; exact Ideal.pow_mem_pow hx p
  have hJle : ∀ k, N ^ (p ^ (k+1)) ≤ N ^ (p ^ k) := fun k =>
    Ideal.pow_le_pow_right (Nat.pow_le_pow_right hp.out.pos k.le_succ)
  have hle0 : N ^ (p ^ 0) ≤ N := by simp
  have h0 : ∀ x ∈ N, x ^ p ∈ N ^ (p ^ 0) := by
    intro x hx; simpa using N.pow_mem_of_mem hx p hp.out.pos
  obtain ⟨ψ₀, hψ₀t, hψ₀f⟩ := exists_lift_quotient_of_pow_mem ht N (N ^ (p ^ 0)) h0 hle0 v φ₀ (fun i => (hv i).symm)
  obtain ⟨φ, hφ0, hφt⟩ := exists_ringHom_lift_of_filtration ht (fun k => N ^ (p ^ k)) hJp hJle haus cpl v ψ₀ hψ₀t
  have hφN : (Ideal.Quotient.mk N).comp φ = φ₀ := by
    rw [← hψ₀f, ← hφ0, ← RingHom.comp_assoc, Ideal.Quotient.factor_comp_mk]
  refine ⟨φ, ⟨hφN, hφt⟩, ?_⟩
  rintro φ' ⟨h1, h2⟩
  refine ringHom_eq_of_filtration ht (fun k => N ^ (p ^ k)) hJp haus φ' φ (fun i => by rw [h2, hφt]) fun x => ?_
  have := congrArg (fun g : R →+* C ⧸ N => g x) (h1.trans hφN.symm)
  simp only [RingHom.comp_apply] at this
  simpa using Ideal.Quotient.eq.mp this

theorem pBasisLiftUniqueOfNilpotent : PBasisLiftUniqueOfNilpotent.{u} p := by
  intro R C _ _ _ _ ι _ _ t ht N a hN φ₀ v hv
  have hle : ∀ n, a ≤ n → N ^ n = ⊥ := fun n h => le_bot_iff.mp ((Ideal.pow_le_pow_right h).trans hN.le)
  have ha : a ≤ p ^ a := (Nat.lt_pow_self hp.out.one_lt).le
  have hJle : ∀ k, N ^ (p ^ (k+1)) ≤ N ^ (p ^ k) := fun k =>
    Ideal.pow_le_pow_right (Nat.pow_le_pow_right hp.out.pos k.le_succ)
  refine existsUnique_ringHom_lift_of_isPBasis_of_isAdicComplete p ht N (fun x hx => ?_) (fun f hf => ⟨f a, fun k => ?_⟩) φ₀ v hv
  · have := hx a; rwa [hle _ ha, Ideal.mem_bot] at this
  · rcases le_total k a with hka | hak
    · exact sub_mem_of_le_of_forall_succ_sub_mem (fun k => N ^ (p ^ k)) hJle f hf hka
    · have h := sub_mem_of_le_of_forall_succ_sub_mem (fun k => N ^ (p ^ k)) hJle f hf hak
      simp only [hle _ ha, Ideal.mem_bot] at h
      rw [show f a - f k = -(f k - f a) by ring, h, neg_zero]; exact Ideal.zero_mem _

theorem pBasisLiftUniqueOfAdicComplete : PBasisLiftUniqueOfAdicComplete.{u} p := by
  intro R C _ _ _ _ ι _ _ t ht N hC φ₀ v hv
  have hsm : ∀ n (x : C), x ∈ (N ^ n • ⊤ : Submodule C C) ↔ x ∈ N ^ n := by
    intro n x; rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hpn : ∀ n, N ^ (p ^ n) ≤ N ^ n := fun n => Ideal.pow_le_pow_right (Nat.lt_pow_self hp.out.one_lt).le
  have hJle : ∀ k, N ^ (p ^ (k+1)) ≤ N ^ (p ^ k) := fun k =>
    Ideal.pow_le_pow_right (Nat.pow_le_pow_right hp.out.pos k.le_succ)
  refine existsUnique_ringHom_lift_of_isPBasis_of_isAdicComplete p ht N (fun x hx => ?_) (fun f hf => ?_) φ₀ v hv
  · refine hC.toIsHausdorff.haus' x fun n => ?_
    rw [SModEq.sub_mem, sub_zero, hsm]; exact hpn n (hx n)
  · have hc := fun {m n : ℕ} (h : m ≤ n) => sub_mem_of_le_of_forall_succ_sub_mem (fun k => N ^ (p ^ k)) hJle f hf h
    obtain ⟨L, hL⟩ := hC.toIsPrecomplete.prec' f fun {m n} hmn => by
      rw [SModEq.sub_mem, hsm, show f m - f n = -(f n - f m) by ring]
      exact (N ^ m).neg_mem (hpn m (hc hmn))
    refine ⟨L, fun k => ?_⟩
    have e1 := hL (p ^ k); rw [SModEq.sub_mem, hsm] at e1
    have e2 := hc (Nat.lt_pow_self hp.out.one_lt (n := k)).le
    have := (N ^ (p ^ k)).sub_mem e2 e1
    rwa [show f (p ^ k) - f k - (f (p ^ k) - L) = L - f k by ring] at this

def orderGeIdeal (ι : Type) (R : Type u) [CommRing R] (n : ℕ) : Ideal (MvPowerSeries ι R) where
  carrier := {f | (n : ℕ∞) ≤ f.order}
  zero_mem' := by simp [MvPowerSeries.order_zero]
  add_mem' := fun {a b} ha hb => le_trans (le_min ha hb) MvPowerSeries.min_order_le_add
  smul_mem' := fun c f hf => by
    simp only [smul_eq_mul, Set.mem_ofPred_eq] at hf ⊢
    exact le_trans hf (le_trans le_add_self MvPowerSeries.le_order_mul)

theorem existsUniqueTaylorMap : ExistsUniqueTaylorMap.{u} p := by
  intro R _ _ ι _ _ t ht
  have : CharP (MvPowerSeries ι R) p :=
    charP_of_injective_algebraMap (R := R) (MvPowerSeries.C_injective (σ := ι) (R := R)) p
  let J : ℕ → Ideal (MvPowerSeries ι R) := fun k => orderGeIdeal ι R (p ^ k)
  have hmem : ∀ k f, f ∈ J k ↔ ((p ^ k : ℕ) : ℕ∞) ≤ f.order := fun _ _ => Iff.rfl
  have hJp : ∀ k, ∀ x ∈ J k, x ^ p ∈ J (k+1) := by
    intro k x hx; rw [hmem] at hx ⊢
    refine le_trans ?_ (MvPowerSeries.le_order_pow p)
    calc ((p ^ (k+1) : ℕ) : ℕ∞) = p • ((p ^ k : ℕ) : ℕ∞) := by rw [nsmul_eq_mul]; push_cast; ring
      _ ≤ p • x.order := nsmul_le_nsmul_right hx p
  have hJle : ∀ k, J (k+1) ≤ J k := fun k x hx => (hmem _ _).mpr
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right hp.out.pos k.le_succ) ((hmem _ _).mp hx))
  have haus : ∀ x, (∀ k, x ∈ J k) → x = 0 := by
    intro x hx
    rw [← MvPowerSeries.order_eq_top_iff]
    by_contra hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have h1 := hx n; rw [hmem, ← hn] at h1
    have h2 : p ^ n ≤ n := by exact_mod_cast h1
    have h3 := Nat.lt_pow_self hp.out.one_lt (n := n)
    omega
  have hJ0 : ∀ f, f ∈ J 0 ↔ MvPowerSeries.constantCoeff f = 0 := by
    intro f; rw [hmem]; simpa using MvPowerSeries.one_le_order_iff_constCoeff_eq_zero
  have cpl : ∀ f : ℕ → MvPowerSeries ι R, (∀ k, f (k+1) - f k ∈ J k) → ∃ L, ∀ k, L - f k ∈ J k := by
    intro f hf
    have hc := fun {m n : ℕ} (h : m ≤ n) => sub_mem_of_le_of_forall_succ_sub_mem J hJle f hf h
    let L : MvPowerSeries ι R := fun d => MvPowerSeries.coeff d (f d.degree)
    refine ⟨L, fun k => ?_⟩
    rw [hmem]
    refine MvPowerSeries.le_order fun d hd => ?_
    rw [map_sub, sub_eq_zero]
    show MvPowerSeries.coeff d (f d.degree) = MvPowerSeries.coeff d (f k)
    have hd' : d.degree < p ^ k := by exact_mod_cast hd
    have hm : d.degree < p ^ (min d.degree k) := by
      rcases le_total d.degree k with h | h
      · rw [min_eq_left h]; exact Nat.lt_pow_self hp.out.one_lt
      · rw [min_eq_right h]; exact hd'
    have e1 := MvPowerSeries.coeff_of_lt_order (d := d)
      (lt_of_lt_of_le (by exact_mod_cast hm) ((hmem _ _).mp (hc (min_le_left d.degree k))))
    have e2 := MvPowerSeries.coeff_of_lt_order (d := d)
      (lt_of_lt_of_le (by exact_mod_cast hm) ((hmem _ _).mp (hc (min_le_right d.degree k))))
    rw [map_sub, sub_eq_zero] at e1 e2
    rw [e1, e2]
  let ψ₀ : R →+* MvPowerSeries ι R ⧸ J 0 := (Ideal.Quotient.mk (J 0)).comp (algebraMap R (MvPowerSeries ι R))
  let v : ι → MvPowerSeries ι R := fun i => algebraMap R (MvPowerSeries ι R) (t i) + MvPowerSeries.X i
  have hψ₀ : ∀ i, ψ₀ (t i) = Ideal.Quotient.mk _ (v i) := by
    intro i; rw [RingHom.comp_apply, Ideal.Quotient.eq, hJ0]; simp [v]
  obtain ⟨T, hT0, hTt⟩ := exists_ringHom_lift_of_filtration ht J hJp hJle haus cpl v ψ₀ hψ₀
  have hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g := by
    intro g
    have := congrArg (fun h : R →+* MvPowerSeries ι R ⧸ J 0 => h g) hT0
    simp only [RingHom.comp_apply, ψ₀] at this
    have h' := (hJ0 _).mp (Ideal.Quotient.eq.mp this)
    rw [map_sub, sub_eq_zero] at h'
    rw [h', MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨T, ⟨hTt, hTc⟩, ?_⟩
  rintro T' ⟨h1, h2⟩
  exact ringHom_eq_of_filtration ht J hJp haus T' T (fun i => by rw [h1, hTt])
    (fun x => by rw [hJ0, map_sub, h2, hTc, sub_self])

theorem ringHomEqOfValuationClosePBasis : RingHomEqOfValuationClosePBasis.{u} p := by
  intro K Ω _ _ _ _ ι _ _ t ht w φ ψ ρ hρ hφ hψ hd h1
  have key : ∀ k g, w (φ g - ψ g) ≤ ρ ^ (p ^ k) := by
    intro k; induction k with
    | zero => intro g; simpa using hd g
    | succ k ih =>
      intro g
      rw [eq_sum_pMonomial_mul_components_pow ht g]
      simp only [map_sum, map_mul, map_pow, map_pMonomial]
      rw [show ψ ∘ t = φ ∘ t from funext fun i => (h1 i).symm, ← sum_sub_distrib]
      apply Valuation.map_sum_le
      intro I _
      rw [← mul_sub, ← sub_pow_char, map_mul, map_pow]
      calc w (pMonomial p (φ ∘ t) I) * w (φ (components ht g I) - ψ (components ht g I)) ^ p
          ≤ 1 * (ρ ^ p ^ k) ^ p := by
            refine mul_le_mul' ?_ (pow_le_pow_left₀ zero_le (ih _) p)
            rw [← map_pMonomial]; exact hφ _
        _ = ρ ^ p ^ (k+1) := by rw [one_mul, ← pow_mul, pow_succ]
  refine RingHom.ext fun g => ?_
  rw [← sub_eq_zero, ← w.zero_iff]
  by_contra hne
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr hne) hρ
  have h2 : ρ ^ p ^ n ≤ ρ ^ n :=
    pow_le_pow_of_le_one zero_le hρ.le (Nat.lt_pow_self hp.out.one_lt).le
  exact absurd ((key n g).trans h2) (not_le.mpr hn)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
