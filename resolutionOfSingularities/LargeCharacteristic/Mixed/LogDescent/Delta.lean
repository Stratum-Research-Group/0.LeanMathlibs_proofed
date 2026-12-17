import LargeCharacteristic.Mixed.LogDescent.Localize
import LargeCharacteristic.Mixed.LogDescent.FormalFibreMixed
import LargeCharacteristic.Mixed.LogGerm.PStar
import LargeCharacteristic.Mixed.LogGerm.BaseChange
import LargeCharacteristic.Descent.Localize
import LargeCharacteristic.Descent.CompletionEquiv

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

structure LogDeltaAt {d : ℕ} (gau : Gauge (d + 2)) (O : Type u) [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] {ι : Type} [Fintype ι] (e : ι → O) : Prop where
  centre_isPrime : (logOCentre gau O e).IsPrime
  mem_centre_iff : ∀ j, e j ∈ logOCentre gau O e ↔ 0 < logOWeights gau O e j
  saturated : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s g : O, s ∉ logOCentre gau O e →
    s * g ∈ logOIdeal gau O e r → g ∈ logOIdeal gau O e r
  map_ideal : ∀ r : ℝ, 0 < r → r ≤ 1 →
    (logOIdeal gau O e r).map (algebraMap O (logCompletion O)) =
      logDIdeal (logCompletion O) (logOFamily O e) gau gau r
  map_centre : (logOCentre gau O e).map (algebraMap O (logCompletion O)) =
    logPStar (logCompletion O) (logOFamily O e) gau gau
  io_eq_iff : ∀ (y : Ideal O) [y.IsPrime], (∃ j, e j ∈ y) →
    (logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
        (logOVal gau (Localization.AtPrime y) (logSub e y)) =
      logIoValue (logOMu O e) (logOVal gau O e) ↔ logOCentre gau O e ≤ y)
  localize : ∀ (y : Ideal O) [y.IsPrime], (∃ j, e j ∈ y) → logOCentre gau O e ≤ y →
    (∀ r : ℝ, 0 < r → r ≤ 1 → logOIdeal gau (Localization.AtPrime y) (logSub e y) r =
      (logOIdeal gau O e r).map (algebraMap O (Localization.AtPrime y))) ∧
    logOCentre gau (Localization.AtPrime y) (logSub e y) =
      (logOCentre gau O e).map (algebraMap O (Localization.AtPrime y)) ∧
    ∀ j : {j // e j ∈ y}, logOWeights gau (Localization.AtPrime y) (logSub e y) j =
      logOWeights gau O e j.1

def LogDeltaBelow {d : ℕ} (gau : Gauge (d + 2)) (O : Type u) [CommRing O] [IsLocalRing O]
    {ι : Type} [Fintype ι] (e : ι → O) : Prop :=
  ∀ (y : Ideal O) [y.IsPrime], y ≠ maximalIdeal O → (∃ j, e j ∈ y) →
    1 < logOMu (Localization.AtPrime y) (logSub e y) →
    logOWeights gau (Localization.AtPrime y) (logSub e y) ≠ 0 →
    ∃ _ : IsNoetherianRing (Localization.AtPrime y),
      LogDeltaAt gau (Localization.AtPrime y) (logSub e y)

theorem logDelta_comap_map {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (f : A →+* B) [IsLocalHom f] (hf : f.Flat) (I : Ideal A) :
    (I.map f).comap f = I := by
  let _ := f.toAlgebra
  have : Module.Flat A B := hf
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom f›
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Ideal.comap_map_eq_self_of_faithfullyFlat I

def logDelta_derivationCongr {S : Type*} [CommRing S] (inst₁ inst₂ : Algebra ℤ S)
    (D : @Derivation ℤ S S _ _ _ inst₁ _ _) : @Derivation ℤ S S _ _ _ inst₂ _ _ := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  exact D

theorem logDelta_derivationCongr_apply {S : Type*} [CommRing S] (inst₁ inst₂ : Algebra ℤ S)
    (D : @Derivation ℤ S S _ _ _ inst₁ _ _) (x : S) :
    logDelta_derivationCongr inst₁ inst₂ D x = D x := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  rfl

theorem logDelta_perm {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι]
    (e : ι → O) (y₁ : Ideal O) (y' : Ideal (logCompletion O)) [y'.IsPrime]
    (hc : y₁ = y'.comap (algebraMap O (logCompletion O))) :
    ∃ τ : Fin (Fintype.card {j // e j ∈ y₁}) ≃ Fin (logSupportIn (logOFamily O e) y').card,
      ∀ k, (logSupportIn (logOFamily O e) y').orderEmbOfFin rfl (τ k) =
        Fintype.equivFin ι ((Fintype.equivFin {j // e j ∈ y₁}).symm k).1 := by
  have hmemJ : ∀ j : ι, Fintype.equivFin ι j ∈ logSupportIn (logOFamily O e) y' ↔ e j ∈ y₁ := by
    intro j
    rw [logSupportIn, Finset.mem_filter, hc, Ideal.mem_comap]
    simp only [Finset.mem_univ, true_and]
    show algebraMap O (logCompletion O) (e ((Fintype.equivFin ι).symm (Fintype.equivFin ι j))) ∈ y' ↔ _
    rw [Equiv.symm_apply_apply]
  let σ : {j // e j ∈ y₁} ≃ {k : Fin (Fintype.card ι) // k ∈ logSupportIn (logOFamily O e) y'} :=
    { toFun := fun j => ⟨Fintype.equivFin ι j.1, (hmemJ j.1).mpr j.2⟩
      invFun := fun k => ⟨(Fintype.equivFin ι).symm k.1, by
        have h := (hmemJ ((Fintype.equivFin ι).symm k.1)).mp
        rw [Equiv.apply_symm_apply] at h
        exact h k.2⟩
      left_inv := fun j => by simp
      right_inv := fun k => by simp }
  refine ⟨((Fintype.equivFin {j // e j ∈ y₁}).symm.trans σ).trans
      ((logSupportIn (logOFamily O e) y').orderIsoOfFin rfl).symm.toEquiv, fun k => ?_⟩
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp [σ]

private theorem logDelta_mem_map_of_mul_mem {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [IsNoetherianRing R] {I J : Ideal R} {a : R}
    (hJ : ∀ c, a * c ∈ I → c ∈ J) {y : S}
    (hy : algebraMap R S a * y ∈ I.map (algebraMap R S)) : y ∈ J.map (algebraMap R S) := by
  classical
  obtain ⟨n, v, hv⟩ := (Submodule.fg_iff_exists_fin_generating_family).mp (IsNoetherian.noetherian I)
  have hy' := hy
  rw [← hv, Ideal.map_span, ← Set.range_comp] at hy'
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun (R := S)).mp hy'
  simp only [smul_eq_mul, Function.comp_apply] at hz
  let f : Option (Fin n) → R := fun o => o.elim a (fun i => -(v i))
  let x : Option (Fin n) → S := fun o => o.elim y z
  have hsum : ∑ i, algebraMap R S (v i) * z i = algebraMap R S a * y := by
    rw [← hz]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hrel : ∑ o, f o • x o = 0 := by
    simp only [Fintype.sum_option, f, x, Option.elim, Algebra.smul_def, map_neg, neg_mul,
      Finset.sum_neg_distrib, hsum, add_neg_cancel]
  obtain ⟨k, A, Y, hx, hA⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := S) (f := f) (x := x) hrel
  have hyY : y = ∑ j, A none j • Y j := hx none
  rw [hyY]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [Algebra.smul_def]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hJ _ ?_))
  have h1 := hA j
  simp only [Fintype.sum_option, f, Option.elim, neg_mul, Finset.sum_neg_distrib] at h1
  have h2 : a * A none j = ∑ i, v i * A (some i) j := by linear_combination h1
  rw [h2]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
  rw [← hv]
  exact Ideal.subset_span ⟨i, rfl⟩

private theorem logDelta_saturated {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [IsNoetherianRing R] (P : Ideal R) [P.IsPrime] (Q : Ideal S) [hQ : Q.IsPrime]
    (hPQ : P.map (algebraMap R S) = Q) (I : Ideal R) (hI : I.IsPrimary) (hIr : I.radical = P)
    (y s : S) (hs : s ∉ Q) (hsy : s * y ∈ I.map (algebraMap R S)) :
    y ∈ I.map (algebraMap R S) := by
  classical
  induction I using WellFoundedGT.induction generalizing y s with
  | _ I ih =>
  have hIP : I ≤ P := hIr ▸ Ideal.le_radical
  by_cases hEq : I = P
  · subst hEq
    rw [hPQ] at hsy ⊢
    exact (hQ.mem_or_mem hsy).resolve_left hs
  obtain ⟨hItop, hImem⟩ := Ideal.isPrimary_iff.mp hI
  have hex : ∃ N, P ^ N ≤ I := by
    obtain ⟨N, hN⟩ := I.exists_radical_pow_le_of_fg (hIr ▸ IsNoetherian.noetherian P)
    exact ⟨N, hIr ▸ hN⟩
  set N := Nat.find hex with hNdef
  have hN : P ^ N ≤ I := Nat.find_spec hex
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Ideal.one_eq_top, top_le_iff] at hN
    exact hItop hN
  have hN1 : N ≠ 1 := by
    intro h1
    rw [h1, pow_one] at hN
    exact hEq (le_antisymm hIP hN)
  have hNm : ¬ P ^ (N - 1) ≤ I := Nat.find_min hex (by omega)
  obtain ⟨a, haN, haI⟩ := Set.not_subset.mp hNm
  have haP : a ∈ P := Ideal.pow_le_self (by omega) haN
  have hPa : ∀ c ∈ P, c * a ∈ I := by
    intro c hc
    apply hN
    have : N = (N - 1) + 1 := by omega
    rw [this, pow_succ']
    exact Ideal.mul_mem_mul hc haN
  set K : Ideal R := I ⊔ Ideal.span {a} with hK
  set I' : Ideal R := (K.map (algebraMap R (Localization.AtPrime P))).comap
    (algebraMap R (Localization.AtPrime P)) with hI'
  have hmemI' : ∀ c, c ∈ I' ↔ ∃ m ∈ P.primeCompl, m * c ∈ K := fun c =>
    IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl _ K c
  have hKP : K ≤ P := sup_le hIP ((Ideal.span_singleton_le_iff_mem _).mpr haP)
  have hradK : (K.map (algebraMap R (Localization.AtPrime P))).radical =
      maximalIdeal (Localization.AtPrime P) := by
    apply le_antisymm
    · rw [(maximalIdeal.isMaximal _).isPrime.radical_le_iff,
        ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono hKP
    · rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact (Ideal.map_mono hIr.ge).trans
        ((Ideal.map_radical_le _).trans (Ideal.radical_mono (Ideal.map_mono le_sup_left)))
  have hI'prim : I'.IsPrimary :=
    (Ideal.isPrimary_of_isMaximal_radical (hradK ▸ maximalIdeal.isMaximal _)).comap _
  have hI'rad : I'.radical = P := by
    rw [hI', ← Ideal.comap_radical, hradK]
    exact Localization.AtPrime.under_maximalIdeal
  have hII' : I < I' := by
    refine lt_of_le_of_ne (fun c hc => (hmemI' c).mpr ⟨1, P.primeCompl.one_mem, ?_⟩) ?_
    · rw [one_mul]; exact (le_sup_left : I ≤ K) hc
    · intro h
      apply haI
      rw [h, SetLike.mem_coe, hmemI']
      exact ⟨1, P.primeCompl.one_mem, by
        rw [one_mul]; exact (le_sup_right : Ideal.span {a} ≤ K) (Ideal.mem_span_singleton_self a)⟩
  have hyI' : y ∈ I'.map (algebraMap R S) :=
    ih I' hII' hI'prim hI'rad y s hs (Ideal.map_mono hII'.le hsy)
  obtain ⟨n, v, hv⟩ := (Submodule.fg_iff_exists_fin_generating_family).mp (IsNoetherian.noetherian I')
  choose m hm hmv using fun i => (hmemI' (v i)).mp (hv ▸ Ideal.subset_span ⟨i, rfl⟩)
  set u := ∏ i, m i with hu
  have huP : u ∈ P.primeCompl := Submonoid.prod_mem _ fun i _ => hm i
  have huK : ∀ c ∈ I', u * c ∈ K := by
    intro c hc
    rw [← hv] at hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hu, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
      exact Ideal.mul_mem_left _ _ (hmv i)
    | zero => rw [mul_zero]; exact K.zero_mem
    | add x z _ _ hx hz => rw [mul_add]; exact K.add_mem hx hz
    | smul r x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
  have huy : algebraMap R S u * y ∈ K.map (algebraMap R S) := by
    have hle : ∀ w ∈ I'.map (algebraMap R S), algebraMap R S u * w ∈ K.map (algebraMap R S) := by
      intro w hw
      rw [Ideal.map] at hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc, rfl⟩ := hx
        rw [← map_mul]
        exact Ideal.mem_map_of_mem _ (huK c hc)
      | zero => rw [mul_zero]; exact Ideal.zero_mem _
      | add x z _ _ hx hz => rw [mul_add]; exact Ideal.add_mem _ hx hz
      | smul r x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
    exact hle y hyI'
  rw [hK, Ideal.map_sup, Ideal.map_span, Set.image_singleton] at huy
  obtain ⟨i, hi, t, ht, hit⟩ := Submodule.mem_sup.mp huy
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp ht
  have haz : algebraMap R S a * (s * z) ∈ I.map (algebraMap R S) := by
    have h1 : s * (algebraMap R S u * y) ∈ I.map (algebraMap R S) := by
      rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ hsy
    have h2 : algebraMap R S a * (s * z) = s * (algebraMap R S u * y) - s * i := by
      rw [← hit]; ring
    rw [h2]
    exact Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ _ hi)
  have hsz : s * z ∈ Q := by
    rw [← hPQ]
    refine logDelta_mem_map_of_mul_mem (fun c hc => ?_) haz
    rcases hImem hc with h | h
    · exact absurd h haI
    · exact hIr ▸ h
  have hz : z ∈ Q := (hQ.mem_or_mem hsz).resolve_left hs
  have hzI : z * algebraMap R S a ∈ I.map (algebraMap R S) := by
    have hle : P * Ideal.span {a} ≤ I := by
      rw [Ideal.mul_le]
      intro c hc w hw
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
      rw [mul_left_comm]
      exact Ideal.mul_mem_left _ _ (hPa c hc)
    apply Ideal.map_mono hle
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, hPQ]
    exact Ideal.mul_mem_mul hz (Ideal.mem_span_singleton_self _)
  have huyI : algebraMap R S u * y ∈ I.map (algebraMap R S) := by
    rw [← hit]; exact Ideal.add_mem _ hi hzI
  refine logDelta_mem_map_of_mul_mem (fun c hc => ?_) huyI
  rcases hImem (by rwa [mul_comm] at hc) with h | h
  · exact h
  · exact absurd (hIr ▸ h) huP

variable {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)

include hg

theorem logDelta_basic {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {ι : Type} [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e) (hw : logOWeights gau O e ≠ 0) :
    (logOCentre gau O e).IsPrime ∧ (∀ j, e j ∈ logOCentre gau O e ↔ 0 < logOWeights gau O e j) ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s g : O, s ∉ logOCentre gau O e →
        s * g ∈ logOIdeal gau O e r → g ∈ logOIdeal gau O e r) ∧
      (logPStar (logCompletion O) (logOFamily O e) gau gau).IsPrime ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        (logDIdeal (logCompletion O) (logOFamily O e) gau gau r).IsPrimary ∧
        (logDIdeal (logCompletion O) (logOFamily O e) gau gau r).radical =
          logPStar (logCompletion O) (logOFamily O e) gau gau := by
  classical
  obtain ⟨hDg, hchar⟩ := logLocal_completion_isLogGerm hO
  have hgD : gau.Good (ringChar (ResidueField (logCompletion O))) :=
    hg _ (by rw [hchar]; exact hO.le_residueChar)
  have hwD : logEpStar (logCompletion O) (logOFamily O e) gau gau ≠ 0 := by
    intro h
    apply hw
    funext j
    rw [logOWeights_eq_logEpStar e gau j, h]
    rfl
  obtain ⟨hPp, hmem, hprim⟩ := logPStar_isPrime_and_primary gau hgD hDg
  have hprim' := hprim (Or.inl hwD)
  have hfam : ∀ j, logOFamily O e (Fintype.equivFin ι j) = algebraMap O (logCompletion O) (e j) := by
    intro j
    show algebraMap O (logCompletion O) (e ((Fintype.equivFin ι).symm (Fintype.equivFin ι j))) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨?_, ?_, ?_, hPp, hprim'⟩
  · rw [logOCentre_eq_comap e gau]
    exact Ideal.comap_isPrime _ _
  · intro j
    rw [logOCentre_eq_comap e gau, Ideal.mem_comap, ← hfam, hmem, logOWeights_eq_logEpStar e gau j]
  · intro r hr hr1 s g hs hsg
    rw [logOCentre_eq_comap e gau, Ideal.mem_comap] at hs
    rw [logOIdeal_eq_comap e gau, Ideal.mem_comap] at hsg ⊢
    rw [map_mul] at hsg
    rw [mul_comm] at hsg
    rcases (Ideal.isPrimary_iff.mp (hprim' r hr hr1).1).2 hsg with h | h
    · exact h
    · rw [(hprim' r hr hr1).2] at h
      exact absurd h hs

theorem logDelta_weights_nonneg {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {ι : Type} [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e) (j : ι) :
    0 ≤ logOWeights gau O e j := by
  obtain ⟨hDg, hchar⟩ := logLocal_completion_isLogGerm hO
  have hgD : gau.Good (ringChar (ResidueField (logCompletion O))) :=
    hg _ (by rw [hchar]; exact hO.le_residueChar)
  obtain ⟨⟨m, a, f, x, Y, u, w, -, hε⟩, -⟩ := logEpStar_spec gau hgD hDg
  rw [logOWeights_eq_logEpStar e gau j]
  have h := hε.1 (Fintype.equivFin ι j)
  simp only at h
  exact_mod_cast h

theorem logDelta_radical {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {ι : Type} [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e) (hw : logOWeights gau O e ≠ 0)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    (logOIdeal gau O e r).radical = logOCentre gau O e := by
  obtain ⟨-, -, -, -, hprim⟩ := logDelta_basic gau hg hO hw
  rw [logOIdeal_eq_comap e gau, logOCentre_eq_comap e gau, ← Ideal.comap_radical, (hprim r hr hr1).2]

theorem logDelta_comparison {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {ι : Type} [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e) (y₁ : Ideal O) [y₁.IsPrime]
    (hy₁ : ringKrullDim (O ⧸ y₁) = 1) (hj : ∃ j, e j ∈ y₁) (y' : Ideal (logCompletion O))
    [y'.IsPrime] (hy' : y' ∈ (y₁.map (algebraMap O (logCompletion O))).minimalPrimes)
    (hc : y₁ = y'.comap (algebraMap O (logCompletion O))) :
    (logIoValue (logOMu (Localization.AtPrime y₁) (logSub e y₁))
        (logOVal gau (Localization.AtPrime y₁) (logSub e y₁)) =
      logIoValue (logOMu O e) (logOVal gau O e) ↔
        logPStar (logCompletion O) (logOFamily O e) gau gau ≤ y') ∧
    (logPStar (logCompletion O) (logOFamily O e) gau gau ≤ y' →
      (∀ j : {j // e j ∈ y₁}, logOWeights gau (Localization.AtPrime y₁) (logSub e y₁) j =
        logOWeights gau O e j.1) ∧
      ((∀ r : ℝ, 0 < r → r ≤ 1 →
          (logOIdeal gau (Localization.AtPrime y₁) (logSub e y₁) r).map
              (algebraMap _ (logCompletion (Localization.AtPrime y₁))) =
            logDIdeal (logCompletion (Localization.AtPrime y₁))
              (logOFamily (Localization.AtPrime y₁) (logSub e y₁)) gau gau r) →
        (logOCentre gau (Localization.AtPrime y₁) (logSub e y₁)).map
            (algebraMap _ (logCompletion (Localization.AtPrime y₁))) =
          logPStar (logCompletion (Localization.AtPrime y₁))
            (logOFamily (Localization.AtPrime y₁) (logSub e y₁)) gau gau →
        (∀ r : ℝ, 0 < r → r ≤ 1 →
          (logOIdeal gau (Localization.AtPrime y₁) (logSub e y₁) r).map
              (Localization.localRingHom y₁ y' (algebraMap O (logCompletion O)) hc) =
            (logDIdeal (logCompletion O) (logOFamily O e) gau gau r).map
              (algebraMap (logCompletion O) (Localization.AtPrime y'))) ∧
        (logOCentre gau (Localization.AtPrime y₁) (logSub e y₁)).map
            (Localization.localRingHom y₁ y' (algebraMap O (logCompletion O)) hc) =
          (logPStar (logCompletion O) (logOFamily O e) gau gau).map
            (algebraMap (logCompletion O) (Localization.AtPrime y')))) := by
  classical
  have := hO.isDomain
  set p := ringChar (ResidueField O) with hpdef
  have hp : p.Prime := hO.prime_residueChar
  obtain ⟨j₀, hj₀⟩ := hj
  have hpy : ((p : ℕ) : O) ∈ y₁ := by
    obtain ⟨c, hc0⟩ := Ideal.mem_span_singleton'.mp (hO.residueChar_mem j₀)
    rw [← hc0]
    exact y₁.mul_mem_left c hj₀
  have : IsNoetherianRing (logCompletion O) := Excellent.completionFacts_isNoetherianRing O
  obtain ⟨hDg, -⟩ := logLocal_completion_isLogGerm hO
  obtain ⟨-, hdimy'⟩ := logLocalize_fibre hO.excellent hp y₁ hpy y' hy'
  rw [hy₁] at hdimy'
  have hJ : ∃ k, logOFamily O e k ∈ y' := ⟨Fintype.equivFin ι j₀, by
    show algebraMap O (logCompletion O) (e ((Fintype.equivFin ι).symm (Fintype.equivFin ι j₀))) ∈ y'
    rw [Equiv.symm_apply_apply]
    exact hy'.1.2 (Ideal.mem_map_of_mem _ hj₀)⟩
  obtain ⟨-, hS2, hS3, -⟩ := logSpecial_io gau hg hDg y' hJ (Or.inl hdimy')
  obtain ⟨hflatρ, hmax, hsep⟩ := logFormalFibreSep_main hO.excellent hp y₁ hpy y' hy' hc
  set ρ := Localization.localRingHom y₁ y' (algebraMap O (logCompletion O)) hc with hρ
  have hR₁ : LogLocal p₀ d (Localization.AtPrime y₁) (logSub e y₁) :=
    logLocalize_logLocal_loc hO y₁ ⟨j₀, hj₀⟩
  have hι₁ := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime y₁)
  have hι₂ := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime y')
  have hflatι₂ : (algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))).Flat :=
    RingHom.flat_algebraMap_iff.mpr (AdicCompletion.flat_of_isNoetherian _)
  have hflat : ((algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))).comp
      ρ).Flat := RingHom.Flat.comp hflatρ hflatι₂
  obtain ⟨θ, hθ⟩ := logLocalize_exists_completion_map ρ
  have hchar₁ : ringChar (ResidueField (Localization.AtPrime y₁)) = p :=
    logLocalize_residueChar_loc hp y₁ hpy
  have hsep' : IsPSeparable (ringChar (ResidueField (Localization.AtPrime y₁)))
      (ResidueField.map ρ) := by
    rw [hchar₁]
    exact hsep
  let e₁ : Fin (Fintype.card {j // e j ∈ y₁}) → Localization.AtPrime y₁ :=
    fun k => logSub e y₁ ((Fintype.equivFin {j // e j ∈ y₁}).symm k)
  have hD₁ : IsLogGerm (logCompletion (Localization.AtPrime y₁))
      (fun k => algebraMap _ (logCompletion (Localization.AtPrime y₁)) (e₁ k)) p₀ (d + 2) :=
    (logLocal_completion_isLogGerm hR₁).1
  have hDy' := logSpecial_isLogGerm hDg y' hJ
  have hgD₂ : gau.Good (ringChar (ResidueField (logCompletion (Localization.AtPrime y')))) :=
    hg _ hDy'.le_residueChar
  obtain ⟨τ, hτ⟩ := logDelta_perm e y₁ y' hc
  have hfam : (fun k => algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))
      (ρ (e₁ k))) = logSubFamily (logOFamily O e) y' ∘ τ := by
    funext k
    simp only [Function.comp_apply, logSubFamily]
    rw [hτ k]
    show algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))
        (ρ (algebraMap O (Localization.AtPrime y₁) (e ((Fintype.equivFin {j // e j ∈ y₁}).symm k).1))) = _
    rw [hρ, Localization.localRingHom_to_map]
    show _ = algebraMap (logCompletion O) (logCompletion (Localization.AtPrime y'))
      (algebraMap O (logCompletion O)
        (e ((Fintype.equivFin ι).symm (Fintype.equivFin ι
          ((Fintype.equivFin {j // e j ∈ y₁}).symm k).1))))
    rw [Equiv.symm_apply_apply, IsScalarTower.algebraMap_apply (logCompletion O)
      (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))]
  have hD₂ : IsLogGerm (logCompletion (Localization.AtPrime y'))
      (fun k => algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))
        (ρ (e₁ k))) p₀ (d + 2) := by
    rw [hfam]
    exact logLocalize_isLogGerm_comp τ _ hDy'
  obtain ⟨hmu, hval, hep, -, hdI, hpS⟩ :=
    logBaseChange_sep gau hg ρ hι₁ hι₂ hflat hθ hmax hsep' e₁ hD₁ hD₂
  rw [hfam, logTransport_mu_comp] at hmu
  rw [hfam, logTransport_val_comp] at hval
  rw [hfam, logTransport_epStar_comp τ _ gau hgD₂ hDy'] at hep
  rw [hfam] at hdI hpS
  rw [logTransport_pStar_comp τ _ gau hgD₂ hDy'] at hpS
  have hio₁ : logIoValue (logOMu (Localization.AtPrime y₁) (logSub e y₁))
      (logOVal gau (Localization.AtPrime y₁) (logSub e y₁)) =
      logIoValue (logMu (logCompletion (Localization.AtPrime y')) (logSubFamily (logOFamily O e) y'))
        (logVal (logCompletion (Localization.AtPrime y')) (logSubFamily (logOFamily O e) y') gau gau) := by
    rw [logOMu_eq_logMu (logSub e y₁), logOVal_eq_logVal (logSub e y₁) gau, hmu, hval]
    rfl
  have hio : logIoValue (logOMu O e) (logOVal gau O e) =
      logIoValue (logMu (logCompletion O) (logOFamily O e)) (logVal (logCompletion O) (logOFamily O e) gau gau) := by
    rw [logOMu_eq_logMu e, logOVal_eq_logVal e gau]
  refine ⟨by rw [hio₁, hio]; exact hS2, fun hP => ?_⟩
  obtain ⟨hS3d, hS3p, hS3e⟩ := hS3 hP
  have hinj : ∀ I J : Ideal (Localization.AtPrime y'),
      I.map (algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))) =
      J.map (algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))) → I = J := by
    intro I J h
    rw [← logDelta_comap_map _ hflatι₂ I, ← logDelta_comap_map _ hflatι₂ J, h]
  have hcomp : (algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))).comp
      (algebraMap (logCompletion O) (Localization.AtPrime y')) =
      algebraMap (logCompletion O) (logCompletion (Localization.AtPrime y')) :=
    (IsScalarTower.algebraMap_eq _ _ _).symm
  have hdI' : ∀ r : ℝ, 0 < r → r ≤ 1 →
      logDIdeal (logCompletion (Localization.AtPrime y'))
          (logSubFamily (logOFamily O e) y' ∘ τ) gau gau r =
        Ideal.map θ (logDIdeal (logCompletion (Localization.AtPrime y₁))
          (logOFamily (Localization.AtPrime y₁) (logSub e y₁)) gau gau r) := hdI
  have hpS' : logPStar (logCompletion (Localization.AtPrime y')) (logSubFamily (logOFamily O e) y')
      gau gau = Ideal.map θ (logPStar (logCompletion (Localization.AtPrime y₁))
        (logOFamily (Localization.AtPrime y₁) (logSub e y₁)) gau gau) := hpS
  refine ⟨fun j => ?_, fun hI₁ hP₁ => ⟨fun r hr hr1 => hinj _ _ ?_, hinj _ _ ?_⟩⟩
  · rw [logOWeights_eq_logEpStar (logSub e y₁) gau j, logOWeights_eq_logEpStar e gau j.1]
    have h1 := congrFun hep (Fintype.equivFin {j // e j ∈ y₁} j)
    simp only [Function.comp_apply] at h1
    rw [hS3e, hτ, Equiv.symm_apply_apply] at h1
    exact h1.symm
  · rw [Ideal.map_map, Ideal.map_map, ← hθ, ← Ideal.map_map, hI₁ r hr hr1, ← hdI' r hr hr1,
      logTransport_dIdeal_comp, hS3d r hr hr1, hcomp]
  · rw [Ideal.map_map, Ideal.map_map, ← hθ, ← Ideal.map_map, hP₁, ← hpS', hS3p, hcomp]

theorem logDelta_centre {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {ι : Type} [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e) (_hmu : 1 < logOMu O e)
    (hw : logOWeights gau O e ≠ 0) [(logOCentre gau O e).IsPrime]
    [(logPStar (logCompletion O) (logOFamily O e) gau gau).IsPrime]
    (_hPm : logOCentre gau O e ≠ maximalIdeal O) (hj : ∃ j, e j ∈ logOCentre gau O e)
    (hc : logOCentre gau O e =
      (logPStar (logCompletion O) (logOFamily O e) gau gau).comap (algebraMap O (logCompletion O))) :
    logIoValue (logOMu (Localization.AtPrime (logOCentre gau O e)) (logSub e (logOCentre gau O e)))
        (logOVal gau (Localization.AtPrime (logOCentre gau O e)) (logSub e (logOCentre gau O e))) =
      logIoValue (logOMu O e) (logOVal gau O e) ∧
    (∀ j : {j // e j ∈ logOCentre gau O e},
      logOWeights gau (Localization.AtPrime (logOCentre gau O e)) (logSub e (logOCentre gau O e)) j =
        logOWeights gau O e j.1) ∧
    ((∀ r : ℝ, 0 < r → r ≤ 1 →
        (logOIdeal gau (Localization.AtPrime (logOCentre gau O e)) (logSub e (logOCentre gau O e)) r).map
            (algebraMap _ (logCompletion (Localization.AtPrime (logOCentre gau O e)))) =
          logDIdeal (logCompletion (Localization.AtPrime (logOCentre gau O e)))
            (logOFamily (Localization.AtPrime (logOCentre gau O e)) (logSub e (logOCentre gau O e)))
            gau gau r) →
      (logOCentre gau (Localization.AtPrime (logOCentre gau O e)) (logSub e (logOCentre gau O e))).map
          (algebraMap _ (logCompletion (Localization.AtPrime (logOCentre gau O e)))) =
        logPStar (logCompletion (Localization.AtPrime (logOCentre gau O e)))
          (logOFamily (Localization.AtPrime (logOCentre gau O e)) (logSub e (logOCentre gau O e)))
          gau gau →
      logOCentre gau (Localization.AtPrime (logOCentre gau O e)) (logSub e (logOCentre gau O e)) =
          maximalIdeal (Localization.AtPrime (logOCentre gau O e)) ∧
        ∀ r : ℝ, 0 < r → r ≤ 1 →
          (logOIdeal gau (Localization.AtPrime (logOCentre gau O e)) (logSub e (logOCentre gau O e)) r).map
              (Localization.localRingHom (logOCentre gau O e)
                (logPStar (logCompletion O) (logOFamily O e) gau gau)
                (algebraMap O (logCompletion O)) hc) =
            (logDIdeal (logCompletion O) (logOFamily O e) gau gau r).map
              (algebraMap (logCompletion O)
                (Localization.AtPrime (logPStar (logCompletion O) (logOFamily O e) gau gau)))) := by
  classical
  have := hO.isDomain
  set P := logOCentre gau O e with hPdef
  set Q := logPStar (logCompletion O) (logOFamily O e) gau gau with hQdef
  set p := ringChar (ResidueField O) with hpdef
  have hp : p.Prime := hO.prime_residueChar
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j₀, hj₀⟩ := hj
  have hpy : ((p : ℕ) : O) ∈ P := by
    obtain ⟨c, hc0⟩ := Ideal.mem_span_singleton'.mp (hO.residueChar_mem j₀)
    rw [← hc0]
    exact Ideal.mul_mem_left _ c hj₀
  have : IsNoetherianRing (logCompletion O) := Excellent.completionFacts_isNoetherianRing O
  obtain ⟨hDg, -⟩ := logLocal_completion_isLogGerm hO
  have hεD : logEpStar (logCompletion O) (logOFamily O e) gau gau ≠ 0 := by
    intro h
    apply hw
    funext j
    rw [logOWeights_eq_logEpStar e gau j, h]
    rfl
  have hy : Q.comap (algebraMap O (logCompletion O)) = P := hc.symm
  have hJ : ∃ k, logOFamily O e k ∈ Q := ⟨Fintype.equivFin ι j₀, by
    show algebraMap O (logCompletion O) (e ((Fintype.equivFin ι).symm (Fintype.equivFin ι j₀))) ∈ Q
    rw [Equiv.symm_apply_apply, ← Ideal.mem_comap, hy]
    exact hj₀⟩
  obtain ⟨-, hS2, hS3, -⟩ := logSpecial_io gau hg hDg Q hJ (Or.inr ⟨rfl, hεD⟩)
  obtain ⟨hS3d, hS3p, hS3e⟩ := hS3 le_rfl
  have hioD := hS2.mpr le_rfl
  have hR₁ : LogLocal p₀ d (Localization.AtPrime P) (logSub e P) :=
    logLocalize_logLocal_loc hO P ⟨j₀, hj₀⟩
  have hι₁ := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime P)
  have : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  have : IsNoetherianRing (logCompletion (Localization.AtPrime Q)) :=
    Excellent.completionFacts_isNoetherianRing _
  have hιQ := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime Q)
  have hιid : LocalInvariant.IsLocalCompletion (RingHom.id (logCompletion (Localization.AtPrime Q))) :=
    ⟨hιQ.isAdicComplete, fun n => Ideal.comap_id _, fun n x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨a, rfl⟩⟩
  set ρ := Localization.localRingHom P Q (algebraMap O (logCompletion O)) hc with hρ
  have : IsLocalHom ρ := Localization.isLocalHom_localRingHom _ _ _ hc
  set ρ' := logFibreMap P Q hy with hρ'
  have : IsLocalHom ρ' := RingHom.isLocalHom_comp _ _
  obtain ⟨hflatF, hSreg, B, hB, dB, hdB⟩ := logFormalFibre_fs (p := p) hO.excellent P hpy Q hy
  have hflat : ((RingHom.id (logCompletion (Localization.AtPrime Q))).comp ρ').Flat := by
    rw [RingHom.id_comp]
    exact hflatF
  obtain ⟨θ, hθ⟩ := logLocalize_exists_completion_map ρ
  have hθ' : θ.comp (algebraMap (Localization.AtPrime P) (logCompletion (Localization.AtPrime P))) =
      (RingHom.id (logCompletion (Localization.AtPrime Q))).comp ρ' := by
    rw [RingHom.id_comp]
    exact hθ
  have hchar₁ := logLocalize_residueChar_loc hp P hpy
  have hb : IsPBasis (ringChar (ResidueField (Localization.AtPrime P)))
      (fun i : B => residue (Localization.AtPrime P) (i : Localization.AtPrime P)) := by
    rw [hchar₁]
    exact hB
  let e₁ : Fin (Fintype.card {j // e j ∈ P}) → Localization.AtPrime P :=
    fun k => logSub e P ((Fintype.equivFin {j // e j ∈ P}).symm k)
  have hD₁ : IsLogGerm (logCompletion (Localization.AtPrime P))
      (fun k => algebraMap _ (logCompletion (Localization.AtPrime P)) (e₁ k)) p₀ (d + 2) :=
    (logLocal_completion_isLogGerm hR₁).1
  have hDQ := logSpecial_isLogGerm hDg Q hJ
  have hgE : gau.Good (ringChar (ResidueField (logCompletion (Localization.AtPrime Q)))) :=
    hg _ hDQ.le_residueChar
  obtain ⟨τ, hτ⟩ := logDelta_perm e P Q hc
  have hfam : (fun k => RingHom.id (logCompletion (Localization.AtPrime Q)) (ρ' (e₁ k))) =
      logSubFamily (logOFamily O e) Q ∘ τ := by
    funext k
    simp only [Function.comp_apply, logSubFamily, RingHom.id_apply]
    rw [hτ k]
    show algebraMap (Localization.AtPrime Q) (logCompletion (Localization.AtPrime Q))
        (Localization.localRingHom P Q (algebraMap O (logCompletion O)) hy.symm
          (algebraMap O (Localization.AtPrime P) (e ((Fintype.equivFin {j // e j ∈ P}).symm k).1))) = _
    rw [Localization.localRingHom_to_map]
    show _ = algebraMap (logCompletion O) (logCompletion (Localization.AtPrime Q))
      (algebraMap O (logCompletion O)
        (e ((Fintype.equivFin ι).symm (Fintype.equivFin ι
          ((Fintype.equivFin {j // e j ∈ P}).symm k).1))))
    rw [Equiv.symm_apply_apply, IsScalarTower.algebraMap_apply (logCompletion O)
      (Localization.AtPrime Q) (logCompletion (Localization.AtPrime Q))]
  have hD₂ : IsLogGerm (logCompletion (Localization.AtPrime Q))
      (fun k => RingHom.id (logCompletion (Localization.AtPrime Q)) (ρ' (e₁ k))) p₀ (d + 2) := by
    rw [hfam]
    exact logLocalize_isLogGerm_comp τ _ hDQ
  obtain ⟨hmu', hval, hep, -, hdI, hpS⟩ := logBaseChange_fs gau hg ρ' hι₁ hιid hflat hθ' hSreg
    (fun i : B => (i : Localization.AtPrime P)) hb (fun i => logDelta_derivationCongr _ _ (dB i))
    (fun i j => by rw [logDelta_derivationCongr_apply]; convert hdB i j) e₁ hD₁ hD₂
  rw [hfam, logTransport_mu_comp] at hmu'
  rw [hfam, logTransport_val_comp] at hval
  rw [hfam, logTransport_epStar_comp τ _ gau hgE hDQ] at hep
  rw [hfam] at hdI hpS
  rw [logTransport_pStar_comp τ _ gau hgE hDQ] at hpS
  have hdI' : ∀ r : ℝ, 0 < r → r ≤ 1 →
      logDIdeal (logCompletion (Localization.AtPrime Q)) (logSubFamily (logOFamily O e) Q ∘ τ) gau gau r =
        Ideal.map θ (logDIdeal (logCompletion (Localization.AtPrime P))
          (logOFamily (Localization.AtPrime P) (logSub e P)) gau gau r) := hdI
  have hpS' : logPStar (logCompletion (Localization.AtPrime Q)) (logSubFamily (logOFamily O e) Q)
      gau gau = Ideal.map θ (logPStar (logCompletion (Localization.AtPrime P))
        (logOFamily (Localization.AtPrime P) (logSub e P)) gau gau) := hpS
  have hio₁ : logIoValue (logOMu (Localization.AtPrime P) (logSub e P))
      (logOVal gau (Localization.AtPrime P) (logSub e P)) =
      logIoValue (logMu (logCompletion (Localization.AtPrime Q)) (logSubFamily (logOFamily O e) Q))
        (logVal (logCompletion (Localization.AtPrime Q)) (logSubFamily (logOFamily O e) Q) gau gau) := by
    rw [logOMu_eq_logMu (logSub e P), logOVal_eq_logVal (logSub e P) gau, hmu', hval]
    rfl
  have hio : logIoValue (logOMu O e) (logOVal gau O e) =
      logIoValue (logMu (logCompletion O) (logOFamily O e)) (logVal (logCompletion O) (logOFamily O e) gau gau) := by
    rw [logOMu_eq_logMu e, logOVal_eq_logVal e gau]
  have hflatQ : (algebraMap (Localization.AtPrime Q) (logCompletion (Localization.AtPrime Q))).Flat :=
    RingHom.flat_algebraMap_iff.mpr (AdicCompletion.flat_of_isNoetherian _)
  have hinj : ∀ I J : Ideal (Localization.AtPrime Q),
      I.map (algebraMap (Localization.AtPrime Q) (logCompletion (Localization.AtPrime Q))) =
      J.map (algebraMap (Localization.AtPrime Q) (logCompletion (Localization.AtPrime Q))) → I = J := by
    intro I J h
    rw [← logDelta_comap_map _ hflatQ I, ← logDelta_comap_map _ hflatQ J, h]
  have hcomp : (algebraMap (Localization.AtPrime Q) (logCompletion (Localization.AtPrime Q))).comp
      (algebraMap (logCompletion O) (Localization.AtPrime Q)) =
      algebraMap (logCompletion O) (logCompletion (Localization.AtPrime Q)) :=
    (IsScalarTower.algebraMap_eq _ _ _).symm
  refine ⟨by rw [hio₁, hio]; exact hioD, fun j => ?_, fun hI₁ hP₁ => ⟨?_, fun r hr hr1 => hinj _ _ ?_⟩⟩
  · rw [logOWeights_eq_logEpStar (logSub e P) gau j, logOWeights_eq_logEpStar e gau j.1]
    have h1 := congrFun hep (Fintype.equivFin {j // e j ∈ P} j)
    simp only [Function.comp_apply] at h1
    rw [hS3e, hτ, Equiv.symm_apply_apply] at h1
    exact h1.symm
  · have hmaxE : Q.map (algebraMap (logCompletion O) (logCompletion (Localization.AtPrime Q))) =
        maximalIdeal (logCompletion (Localization.AtPrime Q)) := by
      rw [← hcomp, ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal,
        ← AdicCompletion.maximalIdeal_eq_map]
    have hρθ : ρ' = θ.comp (algebraMap (Localization.AtPrime P)
        (logCompletion (Localization.AtPrime P))) := by
      rw [hθ', RingHom.id_comp]
    have h1 : (logOCentre gau (Localization.AtPrime P) (logSub e P)).map ρ' =
        maximalIdeal (logCompletion (Localization.AtPrime Q)) := by
      rw [hρθ, ← Ideal.map_map, hP₁, ← hpS', hS3p, hmaxE]
    rw [← logDelta_comap_map ρ' hflatF (logOCentre gau (Localization.AtPrime P) (logSub e P)), h1,
      IsLocalRing.maximalIdeal_comap]
  · rw [Ideal.map_map, Ideal.map_map, ← hθ, ← Ideal.map_map, hI₁ r hr hr1, ← hdI' r hr hr1,
      logTransport_dIdeal_comp, hS3d r hr hr1, hcomp]

theorem logDelta_maximal {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {ι : Type} [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e) (hw : logOWeights gau O e ≠ 0)
    (hPm : logOCentre gau O e = maximalIdeal O) :
    (∀ r : ℝ, 0 < r → r ≤ 1 → (logOIdeal gau O e r).map (algebraMap O (logCompletion O)) =
      logDIdeal (logCompletion O) (logOFamily O e) gau gau r) ∧
    (logOCentre gau O e).map (algebraMap O (logCompletion O)) =
      logPStar (logCompletion O) (logOFamily O e) gau gau := by
  classical
  obtain ⟨hPp, -, -, hQp, hprim⟩ := logDelta_basic gau hg hO hw
  have : IsNoetherianRing (logCompletion O) := Excellent.completionFacts_isNoetherianRing O
  set D := logCompletion O
  set Q := logPStar D (logOFamily O e) gau gau
  have hmD : maximalIdeal D = (maximalIdeal O).map (algebraMap O D) :=
    AdicCompletion.maximalIdeal_eq_map
  have hcQ : Q.comap (algebraMap O D) = maximalIdeal O := by
    rw [← logOCentre_eq_comap e gau]; exact hPm
  have hQm : Q = maximalIdeal D := by
    apply le_antisymm (le_maximalIdeal hQp.ne_top)
    have h := Ideal.map_comap_le (f := algebraMap O D) (K := Q)
    rw [hcQ] at h
    rw [hmD]
    exact h

  have hext : ∀ J : Ideal D, ∀ k : ℕ, maximalIdeal D ^ k ≤ J → (J.comap (algebraMap O D)).map (algebraMap O D) = J := by
    intro J k hk
    refine le_antisymm Ideal.map_comap_le fun z hz => ?_
    have hι := LocalInvariant.isLocalCompletion_adicCompletion O
    obtain ⟨o, ho⟩ := hι.surjective_mod_pow k (Ideal.Quotient.mk _ z)
    rw [RingHom.comp_apply, Ideal.Quotient.eq] at ho
    have hpow : maximalIdeal D ^ k = (maximalIdeal O ^ k).map (algebraMap O D) := by
      rw [Ideal.map_pow, ← hmD]
    have hle : maximalIdeal O ^ k ≤ J.comap (algebraMap O D) := by
      rw [← Ideal.map_le_iff_le_comap, ← hpow]; exact hk
    have h1 : algebraMap O D o ∈ J := by
      have := J.add_mem (hk ho) hz
      simpa using this
    have h2 : algebraMap O D o - z ∈ (J.comap (algebraMap O D)).map (algebraMap O D) := by
      have : algebraMap O D o - z ∈ (maximalIdeal O ^ k).map (algebraMap O D) := hpow ▸ ho
      exact Ideal.map_mono hle this
    have h3 : algebraMap O D o ∈ (J.comap (algebraMap O D)).map (algebraMap O D) :=
      Ideal.mem_map_of_mem _ h1
    have := Ideal.sub_mem _ h3 h2
    simpa using this
  refine ⟨fun r hr hr1 => ?_, ?_⟩
  · have hrad : maximalIdeal D ≤ (logDIdeal D (logOFamily O e) gau gau r).radical := by
      rw [(hprim r hr hr1).2, hQm]
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (maximalIdeal D).fg_of_isNoetherianRing
    rw [logOIdeal_eq_comap e gau]
    exact hext _ k hk
  · rw [hPm, ← hmD, hQm]

omit hg in

theorem logDelta_dim_quot_le_one {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (t : Set R) (s₀ : R) (h : maximalIdeal R ∈ (Ideal.span (insert s₀ t)).minimalPrimes) :
    ringKrullDim (R ⧸ Ideal.span t) ≤ 1 := by
  set I := Ideal.span t
  have hIm : I ≤ maximalIdeal R :=
    (Ideal.span_mono (Set.subset_insert s₀ t)).trans h.1.2
  have hs₀ : s₀ ∈ maximalIdeal R := h.1.2 (Ideal.subset_span (Set.mem_insert s₀ t))
  have : Nontrivial (R ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hIm)
  have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hm' : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmin : maximalIdeal (R ⧸ I) ∈ (Ideal.span {Ideal.Quotient.mk I s₀}).minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, ?_⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff, ← hm']
      exact Ideal.mem_map_of_mem _ hs₀
    · intro q ⟨hq, hsq⟩ hqm
      have hle : Ideal.span (insert s₀ t) ≤ q.comap (Ideal.Quotient.mk I) := by
        rw [Ideal.span_le, Set.insert_subset_iff]
        refine ⟨?_, fun x hx => ?_⟩
        · rw [SetLike.mem_coe, Ideal.mem_comap]
          exact hsq (Ideal.subset_span rfl)
        · rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span hx)]
          exact q.zero_mem
      have hc : q.comap (Ideal.Quotient.mk I) ≤ maximalIdeal R := by
        rw [← hm'] at hqm
        calc q.comap (Ideal.Quotient.mk I) ≤ ((maximalIdeal R).map (Ideal.Quotient.mk I)).comap
              (Ideal.Quotient.mk I) := Ideal.comap_mono hqm
          _ = maximalIdeal R := by
            rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
              ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
            exact sup_eq_left.mpr hIm
      have h2 := h.2 ⟨Ideal.comap_isPrime _ q, hle⟩ hc
      rw [← hm']
      calc (maximalIdeal R).map (Ideal.Quotient.mk I) ≤
            (q.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) := Ideal.map_mono h2
        _ = q := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q
  have hht := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast hht

omit hg in

theorem logDelta_dim_map {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (y : Ideal O) [y.IsPrime] :
    ringKrullDim (logCompletion O ⧸ y.map (algebraMap O (logCompletion O))) = ringKrullDim (O ⧸ y) := by
  have : IsLocalRing (O ⧸ y) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hK : (maximalIdeal O).map (Ideal.Quotient.mk y) = maximalIdeal (O ⧸ y) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨E, -⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk y)
    Ideal.Quotient.mk_surjective (maximalIdeal O) (maximalIdeal (O ⧸ y)) hK
  have h1 := ringKrullDim_eq_of_ringEquiv E
  rw [Ideal.mk_ker] at h1
  rw [h1, Excellent.completionFacts_ringKrullDim (O ⧸ y)]

omit hg in

theorem logDelta_map_isRadical {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsDomain O] (hO : IsExcellentRing O) (hp : (ringChar (ResidueField O)).Prime)
    (P : Ideal O) [P.IsPrime] (hpP : ((ringChar (ResidueField O) : ℕ) : O) ∈ P) :
    (P.map (algebraMap O (logCompletion O))).IsRadical := by
  set p := ringChar (ResidueField O)
  have : Fact p.Prime := ⟨hp⟩
  have : IsLocalRing (O ⧸ P) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : CharP (O ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hpP)
  have hO' : IsExcellentRing (O ⧸ P) := ⟨inferInstance, Excellent.gRingStable_quotient P hO.2.1,
    Excellent.finiteTypeStable_jTwo hO.2.2.1, Excellent.finiteTypeStable_universallyCatenary hO.2.2.2⟩
  have hK : (maximalIdeal O).map (Ideal.Quotient.mk P) = maximalIdeal (O ⧸ P) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨E, -⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective (maximalIdeal O) (maximalIdeal (O ⧸ P)) hK
  rw [Ideal.mk_ker] at E
  have hred := Excellent.excFormalFibre_isReduced (O := O ⧸ P) hO' ⊥
  rw [Ideal.map_bot] at hred
  have hred' : IsReduced (AdicCompletion (maximalIdeal (O ⧸ P)) (O ⧸ P)) :=
    (isReduced_of_injective (RingEquiv.quotientBot _).symm.toRingHom
      (RingEquiv.quotientBot _).symm.injective)
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective E.toRingHom E.injective

omit hg in

theorem logDelta_exists_prime {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (P : Ideal O) [hP : P.IsPrime] (hPm : P ≠ maximalIdeal O) (y'' : Ideal (logCompletion O))
    [hy'' : y''.IsPrime] (hcomap : y''.comap (algebraMap O (logCompletion O)) = P)
    (hdim : ringKrullDim (logCompletion O ⧸ y'') = ringKrullDim (O ⧸ P)) :
    ∃ y' : Ideal (logCompletion O), y'.IsPrime ∧ y'' ≤ y' ∧
      y' ∈ ((y'.comap (algebraMap O (logCompletion O))).map
        (algebraMap O (logCompletion O))).minimalPrimes ∧
      ringKrullDim (O ⧸ y'.comap (algebraMap O (logCompletion O))) = 1 ∧
      y'.comap (algebraMap O (logCompletion O)) ≠ maximalIdeal O := by
  classical
  have : IsNoetherianRing (logCompletion O) := Excellent.completionFacts_isNoetherianRing O
  have hmD : maximalIdeal (logCompletion O) = (maximalIdeal O).map (algebraMap O (logCompletion O)) :=
    AdicCompletion.maximalIdeal_eq_map
  have : IsLocalRing (O ⧸ P) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hmR : (maximalIdeal O).map (Ideal.Quotient.mk P) = maximalIdeal (O ⧸ P) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective

  obtain ⟨k, hk⟩ := Excellent.unmixed_exists_nat_dim (O ⧸ P)
  have hPlt : P < maximalIdeal O := lt_of_le_of_ne (le_maximalIdeal hP.ne_top) hPm
  have hk1 : 1 ≤ k := by
    have h1 : ringKrullDim (O ⧸ P) = Order.coheight (⟨P, hP⟩ : PrimeSpectrum O) :=
      logLocalize_dim_quot_prime ⟨P, hP⟩
    have hnot : ¬ IsMax (⟨P, hP⟩ : PrimeSpectrum O) := by
      intro h
      have := h (show (⟨P, hP⟩ : PrimeSpectrum O) ≤ ⟨maximalIdeal O, inferInstance⟩ from hPlt.le)
      exact hPlt.not_ge this
    have h2 := Order.one_le_iff_pos.mpr (Order.coheight_pos.mpr hnot)
    rw [hk] at h1
    have h3 : ((1 : ℕ∞) : WithBot ℕ∞) ≤ (k : WithBot ℕ∞) := by rw [h1]; exact WithBot.coe_le_coe.mpr h2
    exact_mod_cast h3

  obtain ⟨s, hs, hcard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal (O ⧸ P))
  have hsk : s.card = k := by
    have h := hcard
    rw [show (maximalIdeal (O ⧸ P)).height = k by
      have := maximalIdeal_height_eq_ringKrullDim (R := O ⧸ P)
      rw [hk] at this
      exact_mod_cast this] at h
    exact_mod_cast h
  obtain ⟨s₀, hs₀⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  set t := s.erase s₀ with ht
  have hins : insert s₀ (t : Set (O ⧸ P)) = (s : Set (O ⧸ P)) := by
    rw [ht, Finset.coe_erase, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (Finset.mem_coe.mpr hs₀)]
  have htcard : t.card = k - 1 := by rw [ht, Finset.card_erase_of_mem hs₀, hsk]
  have hsm : ∀ r ∈ s, r ∈ maximalIdeal (O ⧸ P) := fun r hr => hs.1.2 (Ideal.subset_span hr)
  set l : O ⧸ P → O := Function.surjInv Ideal.Quotient.mk_surjective with hl
  have hlmk : ∀ r, Ideal.Quotient.mk P (l r) = r := Function.surjInv_eq Ideal.Quotient.mk_surjective
  have hlm : ∀ r ∈ t, l r ∈ maximalIdeal O := by
    intro r hr
    have h := hsm r (Finset.mem_of_mem_erase hr)
    by_contra hn
    have hu := (IsLocalRing.notMem_maximalIdeal.mp hn).map (Ideal.Quotient.mk P)
    rw [hlmk] at hu
    exact ((IsLocalRing.mem_maximalIdeal _).mp h) hu
  set T : Finset O := t.image l with hT
  set J : Ideal (logCompletion O) :=
    y'' ⊔ Ideal.span ((algebraMap O (logCompletion O)) '' (T : Set O)) with hJ

  set S := logCompletion O ⧸ y''
  have : IsLocalRing S := .of_surjective' _ Ideal.Quotient.mk_surjective
  set T' : Finset S := T.image (fun o => Ideal.Quotient.mk y'' (algebraMap O (logCompletion O) o))
  have hT'j : (T' : Set S) ⊆ (Ring.jacobson S : Set S) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    intro z hz
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ho
    rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk y'') Ideal.Quotient.mk_surjective]
    refine Ideal.mem_map_of_mem _ ?_
    rw [hmD]
    exact Ideal.mem_map_of_mem _ (hlm r hr)
  have hT'card : T'.card ≤ k - 1 := by
    calc T'.card ≤ T.card := Finset.card_image_le
      _ ≤ t.card := Finset.card_image_le
      _ = k - 1 := htcard
  have hS := ringKrullDim_le_ringKrullDim_quotient_add_card T' hT'j
  rw [hdim, hk] at hS

  let f : logCompletion O →+* S ⧸ Ideal.span (T' : Set S) :=
    (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk y'')
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hJker : ∀ z ∈ J, f z = 0 := by
    intro z hz
    have hle : J ≤ RingHom.ker f := by
      refine sup_le (fun w hw => ?_) ?_
      · rw [RingHom.mem_ker]
        show Ideal.Quotient.mk _ (Ideal.Quotient.mk y'' w) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hw, map_zero]
      · rw [Ideal.span_le]
        rintro _ ⟨o, ho, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        show Ideal.Quotient.mk _ (Ideal.Quotient.mk y'' (algebraMap O (logCompletion O) o)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Finset.mem_image.mpr ⟨o, ho, rfl⟩)
    exact hle hz
  have hdimJ : 1 ≤ ringKrullDim (logCompletion O ⧸ J) := by
    have h1 := ringKrullDim_le_of_surjective (Ideal.Quotient.lift J f hJker)
      (Ideal.Quotient.lift_surjective_of_surjective J hJker hf)
    have h2 : ((1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Ideal.span (T' : Set S)) := by
      obtain ⟨c, hc⟩ : ∃ c : ℕ, ringKrullDim (S ⧸ Ideal.span (T' : Set S)) = c ∨
          ringKrullDim (S ⧸ Ideal.span (T' : Set S)) = ⊥ ∨
          ringKrullDim (S ⧸ Ideal.span (T' : Set S)) = ⊤ := by
        induction ringKrullDim (S ⧸ Ideal.span (T' : Set S)) using WithBot.recBotCoe with
        | bot => exact ⟨0, Or.inr (Or.inl rfl)⟩
        | coe x =>
          induction x using ENat.recTopCoe with
          | top => exact ⟨0, Or.inr (Or.inr rfl)⟩
          | coe c => exact ⟨c, Or.inl rfl⟩
      rcases hc with hc | hc | hc
      · rw [hc] at hS ⊢
        have hS' : ((k : ℕ) : WithBot ℕ∞) ≤ ((c + T'.card : ℕ) : WithBot ℕ∞) := by
          rw [Nat.cast_add]; exact hS
        have : k ≤ c + T'.card := by exact_mod_cast hS'
        exact_mod_cast (show 1 ≤ c by omega)
      · rw [hc] at hS
        simp at hS
      · rw [hc]; exact le_top
    exact_mod_cast h2.trans h1

  rw [ringKrullDim_quotient, Order.one_le_krullDim_iff] at hdimJ
  obtain ⟨a, b, hab⟩ := hdimJ
  have haJ : J ≤ a.1.asIdeal := (PrimeSpectrum.mem_zeroLocus _ _).mp a.2
  have ham : a.1.asIdeal ≠ maximalIdeal (logCompletion O) := by
    intro h
    have h1 : a.1.asIdeal < b.1.asIdeal := hab
    rw [h] at h1
    exact h1.not_ge (le_maximalIdeal b.1.isPrime.ne_top)
  have : a.1.asIdeal.IsPrime := a.1.isPrime
  obtain ⟨y', hy'p, hay', hy'dim⟩ := logLocalize_exists_coheight_one a.1.asIdeal ham
  set y₁ := y'.comap (algebraMap O (logCompletion O)) with hy₁def
  have hy'm : y' ≠ maximalIdeal (logCompletion O) := by
    intro h
    have hc := logLocalize_dim_quot_prime (⟨y', hy'p⟩ : PrimeSpectrum (logCompletion O))
    rw [hy'dim] at hc
    have hmax : IsMax (⟨y', hy'p⟩ : PrimeSpectrum (logCompletion O)) := by
      intro b _
      show b.asIdeal ≤ y'
      rw [h]
      exact le_maximalIdeal b.isPrime.ne_top
    rw [Order.coheight_eq_zero.mpr hmax] at hc
    exact absurd hc (by decide)
  have hy₁m : y₁ ≠ maximalIdeal O := by
    intro h
    have hle : maximalIdeal (logCompletion O) ≤ y' := by
      have h2 : y₁.map (algebraMap O (logCompletion O)) ≤ y' := Ideal.map_comap_le
      rw [h] at h2
      rw [hmD]
      exact h2
    exact hy'm ((maximalIdeal.isMaximal _).eq_of_le hy'p.ne_top hle).symm
  have hy₁p : y₁.IsPrime := Ideal.comap_isPrime _ _
  have hPy₁ : P ≤ y₁ := by
    rw [← hcomap]
    exact Ideal.comap_mono ((le_sup_left.trans haJ).trans hay')
  have hTy₁ : ∀ r ∈ t, l r ∈ y₁ := by
    intro r hr
    show algebraMap O (logCompletion O) (l r) ∈ y'
    apply hay'
    apply haJ
    apply le_sup_right (a := y'')
    exact Ideal.subset_span ⟨l r, by simp [hT]; exact ⟨r, hr, rfl⟩, rfl⟩
  have hdim₁ : ringKrullDim (O ⧸ y₁) = 1 := by
    apply le_antisymm
    · let f₁ : O ⧸ P →+* O ⧸ y₁ := Ideal.Quotient.factor hPy₁
      have hker : ∀ z ∈ Ideal.span (t : Set (O ⧸ P)), f₁ z = 0 := by
        intro z hz
        have hle : Ideal.span (t : Set (O ⧸ P)) ≤ RingHom.ker f₁ := by
          rw [Ideal.span_le]
          intro r hr
          rw [SetLike.mem_coe, RingHom.mem_ker, ← hlmk r]
          show Ideal.Quotient.mk y₁ (l r) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (hTy₁ r hr)
        exact hle hz
      have hsurj : Function.Surjective f₁ := Ideal.Quotient.factor_surjective hPy₁
      have h1 := ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ f₁ hker)
        (Ideal.Quotient.lift_surjective_of_surjective _ hker hsurj)
      have hs' : maximalIdeal (O ⧸ P) ∈ (Ideal.span (insert s₀ (t : Set (O ⧸ P)))).minimalPrimes := by
        rw [hins]; exact hs
      exact h1.trans (logDelta_dim_quot_le_one _ s₀ hs')
    · have hlt : y₁ < maximalIdeal O := lt_of_le_of_ne (le_maximalIdeal hy₁p.ne_top) hy₁m
      have hnot : ¬ IsMax (⟨y₁, hy₁p⟩ : PrimeSpectrum O) := by
        intro h
        have := h (show (⟨y₁, hy₁p⟩ : PrimeSpectrum O) ≤ ⟨maximalIdeal O, inferInstance⟩ from hlt.le)
        exact hlt.not_ge this
      rw [logLocalize_dim_quot_prime ⟨y₁, hy₁p⟩]
      exact WithBot.coe_le_coe.mpr (Order.one_le_iff_pos.mpr (Order.coheight_pos.mpr hnot))
  refine ⟨y', hy'p, (le_sup_left.trans haJ).trans hay', ?_, hdim₁, hy₁m⟩
  refine ⟨⟨hy'p, Ideal.map_comap_le⟩, fun q hq hqy' => ?_⟩
  by_contra hn
  have hqp : q.IsPrime := hq.1
  have hlt : (⟨q, hqp⟩ : PrimeSpectrum (logCompletion O)) < ⟨y', hy'p⟩ :=
    lt_of_le_of_ne hqy' (fun h => hn (by rw [show q = y' from congrArg PrimeSpectrum.asIdeal h]))
  have h1 := Order.coheight_add_one_le hlt
  have hcy' := logLocalize_dim_quot_prime (⟨y', hy'p⟩ : PrimeSpectrum (logCompletion O))
  rw [hy'dim] at hcy'
  have hcq := logLocalize_dim_quot_prime (⟨q, hqp⟩ : PrimeSpectrum (logCompletion O))
  have hle := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hq.2) (Ideal.Quotient.factor_surjective hq.2)
  rw [logDelta_dim_map y₁, hdim₁, hcq] at hle
  have hcy'' : Order.coheight (⟨y', hy'p⟩ : PrimeSpectrum (logCompletion O)) = 1 := by
    exact_mod_cast hcy'.symm
  rw [hcy''] at h1
  have h2 : Order.coheight (⟨q, hqp⟩ : PrimeSpectrum (logCompletion O)) ≤ 1 := by exact_mod_cast hle
  have h3 := h1.trans h2
  exact absurd h3 (by decide)

theorem logDelta_map_centre (hmap : LogOMapRingEquivProp.{u} gau p₀)
    (hre : LogOReindexProp.{u} gau p₀) {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] {ι : Type} [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e)
    (hmu : 1 < logOMu O e) (hw : logOWeights gau O e ≠ 0) [(logOCentre gau O e).IsPrime]
    [(logPStar (logCompletion O) (logOFamily O e) gau gau).IsPrime]
    (hPm : logOCentre gau O e ≠ maximalIdeal O)
    (hio : logIoValue (logOMu (Localization.AtPrime (logOCentre gau O e))
        (logSub e (logOCentre gau O e)))
        (logOVal gau (Localization.AtPrime (logOCentre gau O e)) (logSub e (logOCentre gau O e))) =
      logIoValue (logOMu O e) (logOVal gau O e))
    (hIH : LogDeltaBelow gau O e) :
    (logOCentre gau O e).map (algebraMap O (logCompletion O)) =
      logPStar (logCompletion O) (logOFamily O e) gau gau := by
  classical
  have := hO.isDomain
  have : IsNoetherianRing (logCompletion O) := Excellent.completionFacts_isNoetherianRing O
  have hc : logOCentre gau O e = (logPStar (logCompletion O) (logOFamily O e) gau gau).comap
      (algebraMap O (logCompletion O)) := logOCentre_eq_comap e gau
  have hle : (logOCentre gau O e).map (algebraMap O (logCompletion O)) ≤
      logPStar (logCompletion O) (logOFamily O e) gau gau := by
    have h := Ideal.map_comap_le (f := algebraMap O (logCompletion O))
      (K := logPStar (logCompletion O) (logOFamily O e) gau gau)
    rwa [← hc] at h
  obtain ⟨-, hmemP, -, -, -⟩ := logDelta_basic gau hg hO hw
  obtain ⟨j₁, hj₁⟩ : ∃ j, 0 < logOWeights gau O e j := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    exact hw (funext fun j => le_antisymm (hno j) (logDelta_weights_nonneg gau hg hO j))
  have hj₁P : e j₁ ∈ logOCentre gau O e := (hmemP j₁).mpr hj₁
  have hp : (ringChar (ResidueField O)).Prime := hO.prime_residueChar
  have hpP : ((ringChar (ResidueField O) : ℕ) : O) ∈ logOCentre gau O e := by
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.mp (hO.residueChar_mem j₁)
    rw [← hc']
    exact Ideal.mul_mem_left _ c hj₁P
  have hrad := logDelta_map_isRadical hO.excellent hp (logOCentre gau O e) hpP
  refine le_antisymm hle ?_
  rw [← hrad.radical, ← Ideal.sInf_minimalPrimes]
  refine le_sInf fun y'' hy'' => ?_
  have hy''p : y''.IsPrime := hy''.1.1
  obtain ⟨hcomap'', hdim''⟩ := logLocalize_fibre hO.excellent hp (logOCentre gau O e) hpP y'' hy''
  obtain ⟨y', hy'p, hy''y', hy'min, hdim₁, hy₁m⟩ :=
    logDelta_exists_prime (logOCentre gau O e) hPm y'' hcomap'' hdim''
  set y₁ := y'.comap (algebraMap O (logCompletion O)) with hy₁def
  have hy₁p : y₁.IsPrime := Ideal.comap_isPrime _ _
  have hPy₁ : logOCentre gau O e ≤ y₁ := by
    rw [← hcomap'']
    exact Ideal.comap_mono hy''y'
  have hj₁y₁ : e j₁ ∈ y₁ := hPy₁ hj₁P

  have h1 := logLocalize_step gau hg hO y₁ hdim₁ ⟨j₁, hj₁y₁⟩
  obtain ⟨hp₂, hR₁, hk₂, heq⟩ :=
    logLocalize_io_double gau hmap hre hO (logOCentre gau O e) y₁ hPy₁ ⟨j₁, hj₁P⟩
  have h2 := (logLocalize_ineq gau hg hmap hre (Localization.AtPrime y₁) (logSub e y₁) hR₁
    ((logOCentre gau O e).map (algebraMap O (Localization.AtPrime y₁))) hk₂).2
  have heq₁ : logIoValue (logOMu (Localization.AtPrime y₁) (logSub e y₁))
      (logOVal gau (Localization.AtPrime y₁) (logSub e y₁)) =
      logIoValue (logOMu O e) (logOVal gau O e) :=
    le_antisymm (h2.trans (heq.trans hio).le) h1
  have hcomp := logDelta_comparison gau hg hO y₁ hdim₁ ⟨j₁, hj₁y₁⟩ y' hy'min rfl
  have hQy' := hcomp.1.mp heq₁
  obtain ⟨hwts, htrans⟩ := hcomp.2 hQy'
  have hmu₁ : 1 < logOMu (Localization.AtPrime y₁) (logSub e y₁) := by
    have h := congrArg (fun z => OrderDual.ofDual (ofLex z).1) heq₁
    simp only [logIoValue, ofLex_toLex, OrderDual.ofDual_toDual] at h
    rw [h]
    exact hmu
  have hw₁ : logOWeights gau (Localization.AtPrime y₁) (logSub e y₁) ≠ 0 := by
    intro h0
    have h := hwts ⟨j₁, hj₁y₁⟩
    rw [h0] at h
    simp only [Pi.zero_apply] at h
    rw [← h] at hj₁
    exact lt_irrefl _ hj₁
  obtain ⟨_, dA⟩ := hIH y₁ hy₁m ⟨j₁, hj₁y₁⟩ hmu₁ hw₁
  have hcen₁ := (dA.io_eq_iff ((logOCentre gau O e).map (algebraMap O (Localization.AtPrime y₁))) hk₂).mp
    (heq.trans (hio.trans heq₁.symm))
  obtain ⟨-, hcen'⟩ := htrans dA.map_ideal dA.map_centre
  set ρ₁ := Localization.localRingHom y₁ y' (algebraMap O (logCompletion O)) rfl with hρ₁
  have hcomm : ρ₁.comp (algebraMap O (Localization.AtPrime y₁)) =
      (algebraMap (logCompletion O) (Localization.AtPrime y')).comp (algebraMap O (logCompletion O)) :=
    RingHom.ext fun x => Localization.localRingHom_to_map _ _ _ rfl x
  intro z hz
  have h3 : algebraMap (logCompletion O) (Localization.AtPrime y') z ∈
      (logPStar (logCompletion O) (logOFamily O e) gau gau).map
        (algebraMap (logCompletion O) (Localization.AtPrime y')) := Ideal.mem_map_of_mem _ hz
  rw [← hcen'] at h3
  have h4 : (logOCentre gau (Localization.AtPrime y₁) (logSub e y₁)).map ρ₁ ≤
      y''.map (algebraMap (logCompletion O) (Localization.AtPrime y')) := by
    refine (Ideal.map_mono hcen₁).trans ?_
    rw [Ideal.map_map, hcomm, ← Ideal.map_map]
    exact Ideal.map_mono hy''.1.2
  have h5 : z ∈ (y''.map (algebraMap (logCompletion O) (Localization.AtPrime y'))).comap
      (algebraMap (logCompletion O) (Localization.AtPrime y')) := h4 h3
  have hdisj : Disjoint (y'.primeCompl : Set (logCompletion O)) y'' :=
    Set.disjoint_left.mpr fun x hx hx'' => hx (hy''y' hx'')
  have h6 : (y''.map (algebraMap (logCompletion O) (Localization.AtPrime y'))).comap
      (algebraMap (logCompletion O) (Localization.AtPrime y')) = y'' :=
    IsLocalization.under_map_of_isPrime_disjoint y'.primeCompl (Localization.AtPrime y') hy''p hdisj
  rw [h6] at h5
  exact h5

theorem logDelta_map_ideal {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {ι : Type} [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e) (hw : logOWeights gau O e ≠ 0)
    [(logOCentre gau O e).IsPrime] [(logPStar (logCompletion O) (logOFamily O e) gau gau).IsPrime]
    (hc : logOCentre gau O e =
      (logPStar (logCompletion O) (logOFamily O e) gau gau).comap (algebraMap O (logCompletion O)))
    (hPD : (logOCentre gau O e).map (algebraMap O (logCompletion O)) =
      logPStar (logCompletion O) (logOFamily O e) gau gau)
    (hloc : ∀ r : ℝ, 0 < r → r ≤ 1 →
      (logOIdeal gau (Localization.AtPrime (logOCentre gau O e)) (logSub e (logOCentre gau O e)) r).map
          (Localization.localRingHom (logOCentre gau O e)
            (logPStar (logCompletion O) (logOFamily O e) gau gau)
            (algebraMap O (logCompletion O)) hc) =
        (logDIdeal (logCompletion O) (logOFamily O e) gau gau r).map
          (algebraMap (logCompletion O)
            (Localization.AtPrime (logPStar (logCompletion O) (logOFamily O e) gau gau))))
    (hprim : ∀ r : ℝ, 0 < r → r ≤ 1 →
      (logOIdeal gau (Localization.AtPrime (logOCentre gau O e)) (logSub e (logOCentre gau O e)) r).radical =
        maximalIdeal (Localization.AtPrime (logOCentre gau O e))) :
    ∀ r : ℝ, 0 < r → r ≤ 1 → (logOIdeal gau O e r).map (algebraMap O (logCompletion O)) =
      logDIdeal (logCompletion O) (logOFamily O e) gau gau r := by
  classical
  intro a ha ha'
  set P := logOCentre gau O e with hPdef
  set D := logCompletion O
  set Q := logPStar D (logOFamily O e) gau gau with hQdef
  set OP := Localization.AtPrime P
  set DQ := Localization.AtPrime Q
  have : IsNoetherianRing D := Excellent.completionFacts_isNoetherianRing O
  have hbasic := logDelta_basic gau hg hO hw
  obtain ⟨hdprim, hdrad⟩ := hbasic.2.2.2.2 a ha ha'
  set b := logOIdeal gau OP (logSub e P) a
  have hbprim : b.IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (hprim a ha ha' ▸ maximalIdeal.isMaximal _)
  have hIprim : (b.comap (algebraMap O OP)).IsPrimary := hbprim.comap _
  have hIrad : (b.comap (algebraMap O OP)).radical = P := by
    rw [← Ideal.comap_radical, hprim a ha ha']
    exact Localization.AtPrime.under_maximalIdeal
  have hIb : (b.comap (algebraMap O OP)).map (algebraMap O OP) = b :=
    IsLocalization.map_under P.primeCompl _ _
  have hcomm : (algebraMap D DQ).comp (algebraMap O D) =
      (Localization.localRingHom P Q (algebraMap O D) hc).comp (algebraMap O OP) := by
    refine RingHom.ext fun x => ?_
    exact (Localization.localRingHom_to_map _ _ _ hc x).symm
  have h4 : ((b.comap (algebraMap O OP)).map (algebraMap O D)).map (algebraMap D DQ) =
      (logDIdeal D (logOFamily O e) gau gau a).map (algebraMap D DQ) := by
    rw [Ideal.map_map, hcomm, ← Ideal.map_map, hIb]
    exact hloc a ha ha'
  have hflat : Module.Flat O D := AdicCompletion.flat_of_isNoetherian _
  have hsatI : ∀ x : D, algebraMap D DQ x ∈
        ((b.comap (algebraMap O OP)).map (algebraMap O D)).map (algebraMap D DQ) →
      x ∈ (b.comap (algebraMap O OP)).map (algebraMap O D) := by
    intro x hx
    obtain ⟨m, hm, hmx⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl _ _ x).mp hx
    exact logDelta_saturated P Q hPD _ hIprim hIrad x m hm hmx
  have hsatD : ∀ x : D, algebraMap D DQ x ∈ (logDIdeal D (logOFamily O e) gau gau a).map
        (algebraMap D DQ) → x ∈ logDIdeal D (logOFamily O e) gau gau a := by
    intro x hx
    obtain ⟨m, hm, hmx⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl _ _ x).mp hx
    rcases (Ideal.isPrimary_iff.mp hdprim).2 (by rwa [mul_comm] at hmx) with h | h
    · exact h
    · have h' : m ∈ logPStar (logCompletion O) (logOFamily O e) gau gau := hdrad ▸ h
      exact absurd h' hm
  have hmapeq : (b.comap (algebraMap O OP)).map (algebraMap O D) =
      logDIdeal D (logOFamily O e) gau gau a := by
    apply le_antisymm
    · intro x hx
      exact hsatD x (h4 ▸ Ideal.mem_map_of_mem _ hx)
    · intro x hx
      exact hsatI x (h4.symm ▸ Ideal.mem_map_of_mem _ hx)
  have hff : Module.FaithfullyFlat O D := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hideal : logOIdeal gau O e a = b.comap (algebraMap O OP) := by
    rw [logOIdeal_eq_comap e gau a, ← hmapeq]
    exact Ideal.comap_map_eq_self_of_faithfullyFlat _
  rw [hideal]
  exact hmapeq

omit hg in

theorem logDelta_atMaximal (hmap : LogOMapRingEquivProp.{u} gau p₀)
    (hre : LogOReindexProp.{u} gau p₀) {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type}
    [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e) :
    (∀ r : ℝ, 0 < r → r ≤ 1 →
      logOIdeal gau (Localization.AtPrime (maximalIdeal O)) (logSub e (maximalIdeal O)) r =
        (logOIdeal gau O e r).map (algebraMap O (Localization.AtPrime (maximalIdeal O)))) ∧
    logOCentre gau (Localization.AtPrime (maximalIdeal O)) (logSub e (maximalIdeal O)) =
      (logOCentre gau O e).map (algebraMap O (Localization.AtPrime (maximalIdeal O))) ∧
    ∀ j : {j // e j ∈ maximalIdeal O},
      logOWeights gau (Localization.AtPrime (maximalIdeal O)) (logSub e (maximalIdeal O)) j =
        logOWeights gau O e j.1 := by
  set R := Localization.AtPrime (maximalIdeal O)
  have hunits : (maximalIdeal O).primeCompl ≤ IsUnit.submonoid O := fun x hx =>
    (IsLocalRing.notMem_maximalIdeal.mp hx)
  let φ : O ≃ₐ[O] R := IsLocalization.atUnits O (maximalIdeal O).primeCompl hunits
  have hφ : ∀ x, φ x = algebraMap O R x := fun x => φ.commutes x
  have hall : ∀ j, e j ∈ maximalIdeal O := hO.mem_maximalIdeal
  let σ : {j // e j ∈ maximalIdeal O} ≃ ι := Equiv.subtypeUnivEquiv hall
  have h1 := hmap O R e φ.toRingEquiv hO
  have := hO.nonempty
  have hR : LogLocal p₀ d R (logSub e (maximalIdeal O)) :=
    logLocalize_logLocal_loc hO _ ⟨Classical.arbitrary ι, hall _⟩
  have h2 := hre R (logSub e (maximalIdeal O)) σ.symm hR
  have hfam : (logSub e (maximalIdeal O)) ∘ σ.symm = fun j => φ.toRingEquiv (e j) := by
    funext j
    simp only [Function.comp_apply, AlgEquiv.coe_ringEquiv, hφ]
    rfl
  rw [hfam] at h2
  have hmapφ : ∀ I : Ideal O, I.map φ.toRingEquiv = I.map (algebraMap O R) := by
    intro I
    have h : (φ.toRingEquiv : O →+* R) = algebraMap O R := RingHom.ext hφ
    rw [← h]
    rfl
  refine ⟨fun r hr hr1 => ?_, ?_, fun j => ?_⟩
  · rw [← h2.2.2.1 r hr hr1, h1.2.2.1 r hr hr1, hmapφ]
  · rw [← h2.2.2.2.1, h1.2.2.2.1, hmapφ]
  · have h3 := congrFun h2.2.2.2.2 (σ j)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h3
    rw [← h3, h1.2.2.2.2]
    rfl

omit hg in

theorem logDelta_double (hmap : LogOMapRingEquivProp.{u} gau p₀)
    (hre : LogOReindexProp.{u} gau p₀) {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type}
    [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e) (y y₁ : Ideal O) [hy : y.IsPrime]
    [hy₁ : y₁.IsPrime] (hyy : y ≤ y₁) (hj : ∃ j, e j ∈ y)
    (y'' : Ideal (Localization.AtPrime y₁)) [y''.IsPrime]
    (hy'' : y'' = y.map (algebraMap O (Localization.AtPrime y₁))) :
    ∃ φ : Localization.AtPrime y'' ≃+* Localization.AtPrime y,
      (∀ x : O, φ (algebraMap _ (Localization.AtPrime y'') (algebraMap O (Localization.AtPrime y₁) x)) =
        algebraMap O (Localization.AtPrime y) x) ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → logOIdeal gau (Localization.AtPrime y) (logSub e y) r =
        (logOIdeal gau (Localization.AtPrime y'') (logSub (logSub e y₁) y'') r).map
          φ) ∧
      logOCentre gau (Localization.AtPrime y) (logSub e y) =
        (logOCentre gau (Localization.AtPrime y'') (logSub (logSub e y₁) y'')).map φ ∧
      ∀ j : {j // e j ∈ y}, logOWeights gau (Localization.AtPrime y) (logSub e y) j =
        logOWeights gau (Localization.AtPrime y'') (logSub (logSub e y₁) y'')
          ⟨⟨j.1, hyy j.2⟩, by rw [hy'']; exact Ideal.mem_map_of_mem _ j.2⟩ := by
  subst hy''
  set R₁ := Localization.AtPrime y₁
  have hdisj : Disjoint (y₁.primeCompl : Set O) y := by
    rw [Set.disjoint_left]
    intro a ha hay
    exact ha (hyy hay)
  set y'' : Ideal R₁ := y.map (algebraMap O R₁) with hy''
  have hc : y''.comap (algebraMap O R₁) = y :=
    IsLocalization.under_map_of_isPrime_disjoint y₁.primeCompl R₁ hy hdisj
  obtain ⟨j₀, hj₀⟩ := hj
  have hR₁ : LogLocal p₀ d R₁ (logSub e y₁) := logLocalize_logLocal_loc hO y₁ ⟨j₀, hyy hj₀⟩
  have hk : ∃ k, logSub e y₁ k ∈ y'' := ⟨⟨j₀, hyy hj₀⟩, Ideal.mem_map_of_mem _ hj₀⟩
  set L := Localization.AtPrime y''
  have hL : LogLocal p₀ d L (logSub (logSub e y₁) y'') := logLocalize_logLocal_loc hR₁ y'' hk
  have hOy : LogLocal p₀ d (Localization.AtPrime y) (logSub e y) :=
    logLocalize_logLocal_loc hO y ⟨j₀, hj₀⟩
  have hinst : IsLocalization.AtPrime L (y''.comap (algebraMap O R₁)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization y₁.primeCompl L y''
  have hpc : (y''.comap (algebraMap O R₁)).primeCompl = y.primeCompl := by
    ext x
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hc]
  have hinst' : IsLocalization y.primeCompl L := by
    have h : IsLocalization (y''.comap (algebraMap O R₁)).primeCompl L := hinst
    rw [hpc] at h
    exact h
  let φ : L ≃ₐ[O] Localization.AtPrime y :=
    IsLocalization.algEquiv y.primeCompl L (Localization.AtPrime y)
  have hmemc : ∀ x : O, algebraMap O R₁ x ∈ y'' ↔ x ∈ y := fun x => by
    rw [← Ideal.mem_comap, hc]
  let τ : {k : {j // e j ∈ y₁} // logSub e y₁ k ∈ y''} ≃ {j // e j ∈ y} :=
    { toFun := fun k => ⟨k.1.1, (hmemc _).mp k.2⟩
      invFun := fun j => ⟨⟨j.1, hyy j.2⟩, (hmemc _).mpr j.2⟩
      left_inv := fun k => rfl
      right_inv := fun j => rfl }
  have h1 := hmap L (Localization.AtPrime y) (logSub (logSub e y₁) y'') φ.toRingEquiv hL
  have h2 := hre (Localization.AtPrime y) (logSub e y) τ hOy
  have hφc : ∀ x : O, φ (algebraMap R₁ L (algebraMap O R₁ x)) =
      algebraMap O (Localization.AtPrime y) x := by
    intro x
    rw [← IsScalarTower.algebraMap_apply, φ.commutes]
  have hfam : (logSub e y) ∘ τ = fun k => φ.toRingEquiv (logSub (logSub e y₁) y'' k) := by
    funext k
    show algebraMap O (Localization.AtPrime y) (e k.1.1) =
      φ (algebraMap R₁ L (algebraMap O R₁ (e k.1.1)))
    rw [hφc]
  rw [hfam] at h2
  refine ⟨φ.toRingEquiv, hφc, fun r hr hr1 => ?_, ?_, fun j => ?_⟩
  · rw [← h2.2.2.1 r hr hr1, h1.2.2.1 r hr hr1]
  · rw [← h2.2.2.2.1, h1.2.2.2.1]
  · have h3 := congrFun h2.2.2.2.2 (τ.symm j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h3
    rw [← h3, h1.2.2.2.2]
    rfl

omit hg in
private theorem logDelta_mu_eq {μ μ' : ℕ} {v v' : LogValue}
    (h : logIoValue μ v = logIoValue μ' v') : μ = μ' := by
  unfold logIoValue at h
  have := congrArg (fun x => OrderDual.ofDual (ofLex x).1) h
  simpa using this

omit hg in
private theorem logDelta_map_inj {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (ρ : A →+* B) [IsLocalHom ρ] (hflat : ρ.Flat) {I J : Ideal A}
    (h : I.map ρ = J.map ρ) : I = J := by
  let _ := ρ.toAlgebra
  have : Module.Flat A B := hflat
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom ρ›
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) I,
    ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) J]
  exact congrArg (Ideal.comap (algebraMap A B)) h

theorem logDelta_io_eq (hmap : LogOMapRingEquivProp.{u} gau p₀)
    (hre : LogOReindexProp.{u} gau p₀) {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] {ι : Type} [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e)
    (hmu : 1 < logOMu O e) (hw : logOWeights gau O e ≠ 0) [(logOCentre gau O e).IsPrime]
    [(logPStar (logCompletion O) (logOFamily O e) gau gau).IsPrime]
    (hio : ∀ (y : Ideal O) [y.IsPrime], y = logOCentre gau O e →
      logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
          (logOVal gau (Localization.AtPrime y) (logSub e y)) =
        logIoValue (logOMu O e) (logOVal gau O e))
    (hPD : (logOCentre gau O e).map (algebraMap O (logCompletion O)) =
      logPStar (logCompletion O) (logOFamily O e) gau gau)
    (hD : ∀ r : ℝ, 0 < r → r ≤ 1 → (logOIdeal gau O e r).map (algebraMap O (logCompletion O)) =
      logDIdeal (logCompletion O) (logOFamily O e) gau gau r)
    (hIH : LogDeltaBelow gau O e) (y : Ideal O) [y.IsPrime] (hj : ∃ j, e j ∈ y) :
    (logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
        (logOVal gau (Localization.AtPrime y) (logSub e y)) =
      logIoValue (logOMu O e) (logOVal gau O e) ↔ logOCentre gau O e ≤ y) ∧
    (logOCentre gau O e ≤ y →
      (∀ r : ℝ, 0 < r → r ≤ 1 → logOIdeal gau (Localization.AtPrime y) (logSub e y) r =
        (logOIdeal gau O e r).map (algebraMap O (Localization.AtPrime y))) ∧
      logOCentre gau (Localization.AtPrime y) (logSub e y) =
        (logOCentre gau O e).map (algebraMap O (Localization.AtPrime y)) ∧
      ∀ j : {j // e j ∈ y}, logOWeights gau (Localization.AtPrime y) (logSub e y) j =
        logOWeights gau O e j.1) := by
  classical
  have := hO.isDomain
  have : IsNoetherianRing (logCompletion O) := Excellent.completionFacts_isNoetherianRing O
  obtain ⟨-, hmemP, -, -, -⟩ := logDelta_basic gau hg hO hw
  obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < logOWeights gau O e j := by
    by_contra h
    push Not at h
    exact hw (funext fun j => le_antisymm (h j) (logDelta_weights_nonneg gau hg hO j))
  have hj₀P : e j₀ ∈ logOCentre gau O e := (hmemP j₀).mpr hj₀
  have hineq := logLocalize_ineq gau hg hmap hre
  have hback : logOCentre gau O e ≤ y →
      logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
          (logOVal gau (Localization.AtPrime y) (logSub e y)) =
        logIoValue (logOMu O e) (logOVal gau O e) := by
    intro hPy
    refine le_antisymm ?_ (hineq O e hO y hj).2
    obtain ⟨hp'', hRy, hk, heq⟩ :=
      logLocalize_io_double gau hmap hre hO (logOCentre gau O e) y hPy ⟨j₀, hj₀P⟩
    have h1 := (hineq _ _ hRy _ hk).2
    rw [heq] at h1
    exact h1.trans (hio _ rfl).le
  by_cases hym : y = maximalIdeal O
  · subst hym
    obtain ⟨hI, hP, hW⟩ := logDelta_atMaximal gau hmap hre hO
    exact ⟨⟨fun _ => le_maximalIdeal (‹(logOCentre gau O e).IsPrime›).ne_top,
      fun _ => logLocalize_io_atMaximal gau hmap hre hO⟩, fun _ => ⟨hI, hP, hW⟩⟩
  obtain ⟨y₁, hp₁, hyy₁, hdim₁⟩ := logLocalize_exists_coheight_one y hym
  have hy₁m : y₁ ≠ maximalIdeal O := by
    intro h
    rw [h, ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (maximalIdeal.isMaximal O))] at hdim₁
    exact zero_ne_one hdim₁
  obtain ⟨j₁, hj₁⟩ := hj
  have hpy₁ : ((ringChar (ResidueField O) : ℕ) : O) ∈ y₁ := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hO.residueChar_mem j₁)
    rw [← hc]
    exact y₁.mul_mem_left c (hyy₁ hj₁)
  have hle : y₁.map (algebraMap O (logCompletion O)) ≤ maximalIdeal (logCompletion O) := by
    rw [Ideal.map_le_iff_le_comap, IsLocalRing.maximalIdeal_comap]
    exact le_maximalIdeal hp₁.ne_top
  obtain ⟨y', hy'⟩ := Ideal.nonempty_minimalPrimes
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hle)
  have hy'p : y'.IsPrime := hy'.1.1
  obtain ⟨hc', -⟩ := logLocalize_fibre hO.excellent hO.prime_residueChar y₁ hpy₁ y' hy'
  have hc : y₁ = y'.comap (algebraMap O (logCompletion O)) := hc'.symm
  have hcompar := logDelta_comparison gau hg hO y₁ hdim₁ ⟨j₁, hyy₁ hj₁⟩ y' hy' hc
  have h1 := logLocalize_step gau hg hO y₁ hdim₁ ⟨j₁, hyy₁ hj₁⟩
  obtain ⟨hp'', hR₁, hk, heqd⟩ := logLocalize_io_double gau hmap hre hO y y₁ hyy₁ ⟨j₁, hj₁⟩
  have h3 : logIoValue (logOMu (Localization.AtPrime y₁) (logSub e y₁))
        (logOVal gau (Localization.AtPrime y₁) (logSub e y₁)) ≤
      logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
        (logOVal gau (Localization.AtPrime y) (logSub e y)) := by
    have := (hineq _ _ hR₁ _ hk).2
    rwa [heqd] at this
  have heq₁ : logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
        (logOVal gau (Localization.AtPrime y) (logSub e y)) =
        logIoValue (logOMu O e) (logOVal gau O e) →
      logIoValue (logOMu (Localization.AtPrime y₁) (logSub e y₁))
        (logOVal gau (Localization.AtPrime y₁) (logSub e y₁)) =
        logIoValue (logOMu O e) (logOVal gau O e) :=
    fun heq => le_antisymm (h3.trans heq.le) h1
  obtain ⟨hflatρ, -, -⟩ := logFormalFibreSep_main hO.excellent hO.prime_residueChar y₁ hpy₁ y' hy' hc
  have hcomp : (Localization.localRingHom y₁ y' (algebraMap O (logCompletion O)) hc).comp
      (algebraMap O (Localization.AtPrime y₁)) =
      (algebraMap (logCompletion O) (Localization.AtPrime y')).comp
        (algebraMap O (logCompletion O)) :=
    RingHom.ext fun x => Localization.localRingHom_to_map y₁ y' (algebraMap O (logCompletion O)) hc x
  have hdisj : Disjoint (y₁.primeCompl : Set O) y :=
    Set.disjoint_left.mpr fun _ hx hxy => hx (hyy₁ hxy)
  have hext : logIoValue (logOMu (Localization.AtPrime y₁) (logSub e y₁))
        (logOVal gau (Localization.AtPrime y₁) (logSub e y₁)) =
        logIoValue (logOMu O e) (logOVal gau O e) →
      ∃ _ : IsNoetherianRing (Localization.AtPrime y₁),
        LogDeltaAt gau (Localization.AtPrime y₁) (logSub e y₁) ∧
        logOCentre gau (Localization.AtPrime y₁) (logSub e y₁) =
          (logOCentre gau O e).map (algebraMap O (Localization.AtPrime y₁)) ∧
        (∀ r : ℝ, 0 < r → r ≤ 1 → logOIdeal gau (Localization.AtPrime y₁) (logSub e y₁) r =
          (logOIdeal gau O e r).map (algebraMap O (Localization.AtPrime y₁))) ∧
        ∀ k : {j // e j ∈ y₁}, logOWeights gau (Localization.AtPrime y₁) (logSub e y₁) k =
          logOWeights gau O e k.1 := by
    intro heq
    have hPy' := hcompar.1.mp heq
    obtain ⟨hW, hcond⟩ := hcompar.2 hPy'
    have hμ₁ : 1 < logOMu (Localization.AtPrime y₁) (logSub e y₁) := by
      rw [logDelta_mu_eq heq]
      exact hmu
    have hj₀y₁ : e j₀ ∈ y₁ := by
      rw [hc, Ideal.mem_comap]
      apply hPy'
      have h := hj₀P
      rw [logOCentre_eq_comap e gau, Ideal.mem_comap] at h
      exact h
    have hw₁ : logOWeights gau (Localization.AtPrime y₁) (logSub e y₁) ≠ 0 := by
      intro h0
      have h := hW ⟨j₀, hj₀y₁⟩
      rw [h0] at h
      rw [← h] at hj₀
      exact lt_irrefl _ hj₀
    obtain ⟨hN, hdel⟩ := hIH y₁ hy₁m ⟨j₀, hj₀y₁⟩ hμ₁ hw₁
    obtain ⟨hIρ, hPρ⟩ := hcond hdel.map_ideal hdel.map_centre
    refine ⟨hN, hdel, ?_, fun r hr hr1 => ?_, hW⟩
    · apply logDelta_map_inj _ hflatρ
      rw [hPρ, Ideal.map_map, hcomp, ← Ideal.map_map, hPD]
    · apply logDelta_map_inj _ hflatρ
      rw [hIρ r hr hr1, Ideal.map_map, hcomp, ← Ideal.map_map, hD r hr hr1]
  have hforward : logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
        (logOVal gau (Localization.AtPrime y) (logSub e y)) =
        logIoValue (logOMu O e) (logOVal gau O e) → logOCentre gau O e ≤ y := by
    intro heq
    obtain ⟨hN, hdel, hP₁, -, -⟩ := hext (heq₁ heq)
    have hle' := (hdel.io_eq_iff _ hk).mp (heqd.trans (heq.trans (heq₁ heq).symm))
    rw [hP₁] at hle'
    calc logOCentre gau O e
        ≤ ((logOCentre gau O e).map (algebraMap O (Localization.AtPrime y₁))).comap
            (algebraMap O (Localization.AtPrime y₁)) := Ideal.le_comap_map
      _ ≤ (y.map (algebraMap O (Localization.AtPrime y₁))).comap
            (algebraMap O (Localization.AtPrime y₁)) := Ideal.comap_mono hle'
      _ = y := IsLocalization.under_map_of_isPrime_disjoint y₁.primeCompl _ ‹_› hdisj
  refine ⟨⟨hforward, hback⟩, fun hPy => ?_⟩
  obtain ⟨hN, hdel, hP₁, hI₁, hW₁⟩ := hext (heq₁ (hback hPy))
  have hPY : logOCentre gau (Localization.AtPrime y₁) (logSub e y₁) ≤
      y.map (algebraMap O (Localization.AtPrime y₁)) := by
    rw [hP₁]
    exact Ideal.map_mono hPy
  obtain ⟨hIL, hPL, hWL⟩ := hdel.localize _ hk hPY
  obtain ⟨φ, hφ, hIφ, hPφ, hWφ⟩ :=
    logDelta_double gau hmap hre hO y y₁ hyy₁ ⟨j₁, hj₁⟩ _ rfl
  have hmap3 : ∀ I : Ideal O, ((I.map (algebraMap O (Localization.AtPrime y₁))).map
      (algebraMap (Localization.AtPrime y₁)
        (Localization.AtPrime (y.map (algebraMap O (Localization.AtPrime y₁)))))).map φ =
      I.map (algebraMap O (Localization.AtPrime y)) := by
    intro I
    have hc3 : ((φ : Localization.AtPrime (y.map (algebraMap O (Localization.AtPrime y₁))) →+*
        Localization.AtPrime y).comp (algebraMap (Localization.AtPrime y₁)
          (Localization.AtPrime (y.map (algebraMap O (Localization.AtPrime y₁)))))).comp
        (algebraMap O (Localization.AtPrime y₁)) = algebraMap O (Localization.AtPrime y) :=
      RingHom.ext hφ
    rw [← hc3, ← Ideal.map_map, ← Ideal.map_map]
    rfl
  refine ⟨fun r hr hr1 => ?_, ?_, fun j => ?_⟩
  · rw [hIφ r hr hr1, hIL r hr hr1, hI₁ r hr hr1, hmap3]
  · rw [hPφ, hPL, hP₁, hmap3]
  · rw [hWφ j, hWL, hW₁]

omit hg in

theorem logDelta_mapRingEquiv : LogOMapRingEquivProp.{u} gau p₀ := by
  intro O O' _ _ _ _ ι _ e φ hO
  have : IsNoetherianRing O := hO.excellent.1
  have : IsNoetherianRing O' := isNoetherianRing_of_ringEquiv O φ
  have hfam : ∀ k, logOFamily O' (fun j => φ (e j)) k =
      CompletionEquiv.completionRingEquiv φ (logOFamily O e k) := fun k => by
    simp only [logOFamily]
    rw [CompletionEquiv.completionRingEquiv_algebraMap]
  rw [logOMu_eq_logMu, logOMu_eq_logMu, logOVal_eq_logVal, logOVal_eq_logVal, logOCentre_eq_comap,
    logOCentre_eq_comap]
  refine ⟨logTransport_mu_eq _ _ _ hfam, logTransport_val_eq _ _ _ hfam gau gau,
    fun r _ _ => ?_, ?_, ?_⟩
  · rw [logOIdeal_eq_comap, logOIdeal_eq_comap, logTransport_dIdeal_eq _ _ _ hfam,
      CompletionEquiv.comap_map_completionRingEquiv]
    rfl
  · rw [logTransport_pStar_eq _ _ _ hfam, CompletionEquiv.comap_map_completionRingEquiv]
    rfl
  · funext j
    rw [logOWeights_eq_logEpStar, logOWeights_eq_logEpStar, logTransport_epStar_eq _ _ _ hfam]

theorem logDelta_reindexProp : LogOReindexProp.{u} gau p₀ := by
  intro O _ _ ι ι' _ _ e σ hO
  have : IsNoetherianRing O := hO.excellent.1
  obtain ⟨hGerm, hchar⟩ := logLocal_completion_isLogGerm hO
  have hgood : gau.Good (ringChar (ResidueField (logCompletion O))) :=
    hg _ (by rw [hchar]; exact hO.le_residueChar)
  let τ : Fin (Fintype.card ι') ≃ Fin (Fintype.card ι) :=
    (Fintype.equivFin ι').symm.trans (σ.trans (Fintype.equivFin ι))
  have hfam : logOFamily O (e ∘ σ) = logOFamily O e ∘ τ := by
    funext k
    simp [logOFamily, τ]
  refine ⟨?_, ?_, fun r _ _ => ?_, ?_, ?_⟩
  · rw [logOMu_eq_logMu, logOMu_eq_logMu, hfam, logTransport_mu_comp]
  · rw [logOVal_eq_logVal, logOVal_eq_logVal, hfam, logTransport_val_comp]
  · rw [logOIdeal_eq_comap, logOIdeal_eq_comap, hfam, logTransport_dIdeal_comp]
  · rw [logOCentre_eq_comap, logOCentre_eq_comap, hfam, logTransport_pStar_comp τ _ gau hgood hGerm]
  · funext j
    rw [Function.comp_apply, logOWeights_eq_logEpStar, logOWeights_eq_logEpStar, hfam,
      logTransport_epStar_comp τ _ gau hgood hGerm]
    simp [τ]

theorem logDelta_all (hmap : LogOMapRingEquivProp.{u} gau p₀) (hre : LogOReindexProp.{u} gau p₀) :
    ∀ (n : ℕ) (O : Type u) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {ι : Type}
      [Fintype ι] (e : ι → O), LogLocal p₀ d O e → 1 < logOMu O e → logOWeights gau O e ≠ 0 →
      ringKrullDim O ≤ (n : WithBot ℕ∞) → LogDeltaAt gau O e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro O _ _ _ ι _ e hO hmu hw hdim
  obtain ⟨hPp, hmemP, hsat, hQp, hprim⟩ := logDelta_basic gau hg hO hw
  have hc : logOCentre gau O e = (logPStar (logCompletion O) (logOFamily O e) gau gau).comap
      (algebraMap O (logCompletion O)) := logOCentre_eq_comap e gau
  have hIH : LogDeltaBelow gau O e := by
    intro y _ hym hj hmuy hwy
    have hlt := Descent.ringKrullDim_localization_lt y hym
    obtain ⟨k, hk⟩ := Excellent.unmixed_exists_nat_dim (Localization.AtPrime y)
    obtain ⟨k', hk'⟩ := Excellent.unmixed_exists_nat_dim O
    have hkn : k < n := by
      rw [hk, hk'] at hlt
      have h2 := hdim
      rw [hk'] at h2
      have h3 : k < k' := by exact_mod_cast hlt
      have h4 : k' ≤ n := by exact_mod_cast h2
      omega
    exact ⟨inferInstance, IH k hkn (Localization.AtPrime y) (logSub e y)
      (logLocalize_logLocal_loc hO y hj) hmuy hwy hk.le⟩

  obtain ⟨j₁, hj₁⟩ : ∃ j, 0 < logOWeights gau O e j := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    exact hw (funext fun j => le_antisymm (hno j) (logDelta_weights_nonneg gau hg hO j))
  have hjP : ∃ j, e j ∈ logOCentre gau O e := ⟨j₁, (hmemP j₁).mpr hj₁⟩
  by_cases hPm : logOCentre gau O e = maximalIdeal O
  · obtain ⟨hD, hPD⟩ := logDelta_maximal gau hg hO hw hPm
    have hio : ∀ (y : Ideal O) [y.IsPrime], y = logOCentre gau O e →
        logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
            (logOVal gau (Localization.AtPrime y) (logSub e y)) =
          logIoValue (logOMu O e) (logOVal gau O e) := by
      intro y _ hy
      rw [hPm] at hy
      subst hy
      exact logLocalize_io_atMaximal gau hmap hre hO
    exact ⟨hPp, hmemP, hsat, hD, hPD,
      fun y _ hj => (logDelta_io_eq gau hg hmap hre hO hmu hw hio hPD hD hIH y hj).1,
      fun y _ hj hPy => (logDelta_io_eq gau hg hmap hre hO hmu hw hio hPD hD hIH y hj).2 hPy⟩
  · obtain ⟨hioP, hwP, hcond⟩ := logDelta_centre gau hg hO hmu hw hPm hjP hc
    have hmuP : 1 < logOMu (Localization.AtPrime (logOCentre gau O e))
        (logSub e (logOCentre gau O e)) := by
      have h := congrArg (fun z => OrderDual.ofDual (ofLex z).1) hioP
      simp only [logIoValue, ofLex_toLex, OrderDual.ofDual_toDual] at h
      rw [h]
      exact hmu
    have hwP' : logOWeights gau (Localization.AtPrime (logOCentre gau O e))
        (logSub e (logOCentre gau O e)) ≠ 0 := by
      intro h0
      have h := hwP ⟨j₁, (hmemP j₁).mpr hj₁⟩
      rw [h0] at h
      simp only [Pi.zero_apply] at h
      rw [← h] at hj₁
      exact lt_irrefl _ hj₁
    obtain ⟨_, hdP⟩ := hIH _ hPm hjP hmuP hwP'
    obtain ⟨hcenP, hloc⟩ := hcond hdP.map_ideal hdP.map_centre
    have hPD := logDelta_map_centre gau hg hmap hre hO hmu hw hPm hioP hIH
    have hLP := logLocalize_logLocal_loc hO (logOCentre gau O e) hjP
    have hprimP : ∀ r : ℝ, 0 < r → r ≤ 1 →
        (logOIdeal gau (Localization.AtPrime (logOCentre gau O e)) (logSub e (logOCentre gau O e)) r).radical =
          maximalIdeal (Localization.AtPrime (logOCentre gau O e)) := by
      intro r hr hr1
      rw [logDelta_radical gau hg hLP hwP' r hr hr1, hcenP]
    have hD := logDelta_map_ideal gau hg hO hw hc hPD hloc hprimP
    have hio : ∀ (y : Ideal O) [y.IsPrime], y = logOCentre gau O e →
        logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
            (logOVal gau (Localization.AtPrime y) (logSub e y)) =
          logIoValue (logOMu O e) (logOVal gau O e) := by
      intro y _ hy
      subst hy
      exact hioP
    exact ⟨hPp, hmemP, hsat, hD, hPD,
      fun y _ hj => (logDelta_io_eq gau hg hmap hre hO hmu hw hio hPD hD hIH y hj).1,
      fun y _ hj hPy => (logDelta_io_eq gau hg hmap hre hO hmu hw hio hPD hD hIH y hj).2 hPy⟩

theorem logDelta_at {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {ι : Type}
    [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e) (hmu : 1 < logOMu O e)
    (hw : logOWeights gau O e ≠ 0) : LogDeltaAt gau O e := by
  obtain ⟨n, hn⟩ := Excellent.unmixed_exists_nat_dim O
  exact logDelta_all gau hg (logDelta_mapRingEquiv gau) (logDelta_reindexProp gau hg) n O e hO hmu hw
    hn.le

end LargeCharacteristic.Mixed
