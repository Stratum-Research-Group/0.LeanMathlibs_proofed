import LargeCharacteristic.Stage.Hypotheses
import LargeCharacteristic.Foundations.Cohen

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

variable {R : Type*} [CommRing R]

def annihilatorSum (R : Type*) [CommRing R] : Ideal R :=
  Ideal.span {a | ∃ P ∈ minimalPrimes R, ∀ y ∈ P, a * y = 0}

def firstIdeal (II : Ideal R) (c : Fin 1 → ℤ) : Ideal R :=
  (annihilatorSum R * II) ^ ((1 - c 0) / 2).toNat

theorem firstIdeal_eq_top (II : Ideal R) (c : Fin 1 → ℤ) (hc : 0 ≤ c) : firstIdeal II c = ⊤ := by
  have h0 : 0 ≤ c 0 := hc 0
  have h : ((1 - c 0) / 2).toNat = 0 := by omega
  rw [firstIdeal, h, pow_zero, Ideal.one_eq_top]

theorem firstIdeal_mul (II : Ideal R) (c c' : Fin 1 → ℤ) :
    firstIdeal II c * firstIdeal II c' ≤ firstIdeal II (c + c') := by
  rw [firstIdeal, firstIdeal, firstIdeal, ← pow_add]
  exact Ideal.pow_le_pow_right (by simp only [Pi.add_apply]; omega)

def firstStage (II : Ideal R) : AffineStage R 1 where
  J := firstIdeal II
  J_eq_top := firstIdeal_eq_top II
  J_mul := firstIdeal_mul II
  lam := fun _ => -2
  lam_ne := fun h => by
    have := congrFun h 0
    simp at this

namespace FirstStage

variable (II : Ideal R)

private theorem monomial_mem {c : Fin 1 → ℤ} {a : R} (h : a ∈ firstIdeal II c) :
    Laurent.monomial c a ∈ (firstStage II).algebra := by
  classical
  intro m
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hm
  · subst hm
    exact h
  · exact Ideal.zero_mem _

private theorem eq_monomial {x : Laurent R 1} {l : Fin 1 → ℤ} (hx : x.IsHomogeneousOfDegree l) :
    x = Laurent.monomial l (x.coeff l) := by
  classical
  rw [← AddMonoidAlgebra.coeff_inj]
  ext m
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h
    rfl
  · exact hx m (Ne.symm h)

private theorem fun_ext_one {f g : Fin 1 → ℤ} (h : f 0 = g 0) : f = g := by
  funext i
  rw [Subsingleton.elim i 0]
  exact h

private theorem firstIdeal_neg_two_mul (m : ℕ) :
    firstIdeal II (fun _ => -2 * (m : ℤ)) = (annihilatorSum R * II) ^ m := by
  rw [firstIdeal]
  congr 1
  omega

private theorem firstIdeal_neg_two :
    firstIdeal II (fun _ => (-2 : ℤ)) = annihilatorSum R * II := by
  rw [firstIdeal]
  rw [show ((1 - (-2 : ℤ)) / 2).toNat = 1 by omega, pow_one]

private def negIdeal (Q : Ideal (firstStage II).algebra) (n : ℤ) : Ideal R :=
  Submodule.comap (AddMonoidAlgebra.lsingle (R := R) (S := R) (fun _ : Fin 1 => n))
    ((Q.restrictScalars R).map (firstStage II).algebra.val.toLinearMap)

private theorem mem_negIdeal {Q : Ideal (firstStage II).algebra} {n : ℤ} {a : R} :
    a ∈ negIdeal II Q n ↔ ∃ y ∈ Q, (y : Laurent R 1) = Laurent.monomial (fun _ => n) a := by
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 h)
    exact ⟨y, hy, e⟩
  · rintro ⟨y, hy, e⟩
    exact Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨y, hy, e⟩)

private theorem mem_of_mem_negIdeal {Q : Ideal (firstStage II).algebra} {n : ℤ} {a : R}
    (h : a ∈ negIdeal II Q n) (x : (firstStage II).algebra)
    (hx : (x : Laurent R 1) = Laurent.monomial (fun _ => n) a) : x ∈ Q := by
  obtain ⟨y, hy, e⟩ := (mem_negIdeal II).1 h
  have : y = x := Subtype.ext (e.trans hx.symm)
  exact this ▸ hy

private theorem pow_le_negIdeal (Q : Ideal (firstStage II).algebra)
    (hK : annihilatorSum R * II ≤ negIdeal II Q (-2)) (m : ℕ) :
    (annihilatorSum R * II) ^ (m + 1) ≤ negIdeal II Q (-2 * ((m : ℤ) + 1)) := by
  induction m with
  | zero =>
    simpa using hK
  | succ m ih =>
    rw [pow_succ, Ideal.mul_le]
    intro a ha k hk
    obtain ⟨y, hy, e⟩ := (mem_negIdeal II).1 (ih ha)
    have hk' : k ∈ firstIdeal II (fun _ => (-2 : ℤ)) := by rw [firstIdeal_neg_two]; exact hk
    refine (mem_negIdeal II).2 ⟨y * ⟨_, monomial_mem II hk'⟩, Ideal.mul_mem_right _ _ hy, ?_⟩
    rw [Subalgebra.coe_mul, e]
    simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single]
    congr 1

open scoped Pointwise in
private theorem annihilatorSum_mul_eq :
    annihilatorSum R * II =
      Ideal.span ({a | ∃ P ∈ minimalPrimes R, ∀ y ∈ P, a * y = 0} * (II : Set R)) := by
  rw [annihilatorSum, ← Ideal.span_mul_span', Ideal.span_eq]

private theorem exists_generator (Q : Ideal (firstStage II).algebra)
    (h : ¬ annihilatorSum R * II ≤ negIdeal II Q (-2)) :
    ∃ u : R, ∃ P ∈ minimalPrimes R, (∀ y ∈ P, u * y = 0) ∧ ∃ b ∈ II,
      u * b ∉ negIdeal II Q (-2) := by
  by_contra hc
  push Not at hc
  apply h
  rw [annihilatorSum_mul_eq, Ideal.span_le]
  rintro _ ⟨u, ⟨P, hP, hPu⟩, b, hb, rfl⟩
  exact hc u P hP hPu b hb

private theorem good_iff (Q : Ideal (firstStage II).algebra) :
    IsGoodPrime (firstStage II).lam Q ↔ ¬ annihilatorSum R * II ≤ negIdeal II Q (-2) := by
  constructor
  · rintro ⟨x, hx, hxQ⟩ hle
    have hc : (x : Laurent R 1).coeff (fun _ => -2) ∈ annihilatorSum R * II := by
      rw [← firstIdeal_neg_two]; exact x.2 _
    exact hxQ (mem_of_mem_negIdeal II (hle hc) x (eq_monomial hx))
  · intro h
    obtain ⟨a, haK, ha⟩ := SetLike.not_le_iff_exists.1 h
    have ha' : a ∈ firstIdeal II (fun _ => (-2 : ℤ)) := by rw [firstIdeal_neg_two]; exact haK
    refine ⟨⟨_, monomial_mem II ha'⟩, Laurent.monomial_isHomogeneousOfDegree _ _, fun hQ => ha ?_⟩
    exact (mem_negIdeal II).2 ⟨_, hQ, rfl⟩

private theorem coeff_monomial_self (l : Fin 1 → ℤ) (a : R) :
    (Laurent.monomial l a).coeff l = a := by
  classical
  simp [Laurent.monomial, AddMonoidAlgebra.coeff_single]

private theorem exists_generator_of_good (Q : Ideal (firstStage II).algebra)
    (hQ : IsGoodPrime (firstStage II).lam Q) :
    ∃ u : R, ∃ P ∈ minimalPrimes R, (∀ y ∈ P, u * y = 0) ∧ ∃ b ∈ II,
      ∃ h : Laurent.monomial (fun _ => (-2 : ℤ)) (u * b) ∈ (firstStage II).algebra,
        (⟨_, h⟩ : (firstStage II).algebra) ∉ Q := by
  obtain ⟨u, P, hP, hPu, b, hb, hub⟩ := exists_generator II Q ((good_iff II Q).1 hQ)
  have hK : u * b ∈ firstIdeal II (fun _ => (-2 : ℤ)) := by
    rw [firstIdeal_neg_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨P, hP, hPu⟩) hb
  exact ⟨u, P, hP, hPu, b, hb, monomial_mem II hK,
    fun hQ' => hub ((mem_negIdeal II).2 ⟨_, hQ', rfl⟩)⟩

private theorem sum_component (x : Laurent R 1) :
    x = ∑ l ∈ x.coeff.support, Laurent.monomial l (x.coeff l) := by
  classical
  rw [← AddMonoidAlgebra.coeff_inj]
  ext m
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hm : m ∈ x.coeff.support
  · rw [Finset.sum_eq_single m]
    · simp [Laurent.monomial, AddMonoidAlgebra.coeff_single]
    · intro b _ hb
      simp [Laurent.monomial, AddMonoidAlgebra.coeff_single, hb]
    · intro h
      exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · simpa using hm
    · intro b hb
      have : b ≠ m := fun h => hm (h ▸ hb)
      simp [Laurent.monomial, AddMonoidAlgebra.coeff_single, this]

theorem S1 [IsNoetherianRing R] : (firstStage II).S1 := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (annihilatorSum R * II) :
    (annihilatorSum R * II).FG)
  refine ⟨insert (Laurent.tau 0 : Laurent R 1) (s.image (Laurent.monomial (fun _ => (-2 : ℤ)))),
    le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    rw [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact (firstStage II).tau_mem 0
    · rw [Finset.coe_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      apply monomial_mem
      rw [firstIdeal_neg_two, ← hs]
      exact Ideal.subset_span hk
  · set A := Algebra.adjoin R
      (↑(insert (Laurent.tau 0 : Laurent R 1) (s.image (Laurent.monomial (fun _ => (-2 : ℤ))))
        : Finset (Laurent R 1)) : Set (Laurent R 1)) with hA
    have hτ : (Laurent.tau 0 : Laurent R 1) ∈ A := Algebra.subset_adjoin (by simp)
    have hgen : annihilatorSum R * II ≤ Submodule.comap
        (AddMonoidAlgebra.lsingle (R := R) (S := R) (fun _ : Fin 1 => (-2 : ℤ)))
        (Subalgebra.toSubmodule A) := by
      rw [← hs, Ideal.span_le]
      intro k hk
      exact Algebra.subset_adjoin (Finset.mem_coe.2
        (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k, hk, rfl⟩)))
    have hpow : ∀ m : ℕ, (annihilatorSum R * II) ^ m ≤ Submodule.comap
        (AddMonoidAlgebra.lsingle (R := R) (S := R) (fun _ : Fin 1 => -2 * (m : ℤ)))
        (Subalgebra.toSubmodule A) := by
      intro m
      induction m with
      | zero =>
        intro a _
        show AddMonoidAlgebra.single _ a ∈ A
        have e : (fun _ : Fin 1 => -2 * ((0 : ℕ) : ℤ)) = 0 := by funext; simp
        rw [e, show (AddMonoidAlgebra.single 0 a : Laurent R 1) = algebraMap R (Laurent R 1) a by
          simp [AddMonoidAlgebra.coe_algebraMap]]
        exact Subalgebra.algebraMap_mem A a
      | succ m ih =>
        rw [pow_succ, Ideal.mul_le]
        intro a ha k hk
        have h1 : AddMonoidAlgebra.single _ a ∈ A := ih ha
        have h2 : AddMonoidAlgebra.single _ k ∈ A := hgen hk
        show AddMonoidAlgebra.single _ (a * k) ∈ A
        have e : (fun _ : Fin 1 => -2 * (((m + 1 : ℕ)) : ℤ)) =
            (fun _ : Fin 1 => -2 * (m : ℤ)) + (fun _ : Fin 1 => (-2 : ℤ)) := by
          apply fun_ext_one; simp only [Pi.add_apply]; push_cast; ring
        rw [e, ← AddMonoidAlgebra.single_mul_single]
        exact A.mul_mem h1 h2
    intro x hx
    rw [sum_component x]
    refine Subalgebra.sum_mem _ fun l _ => ?_
    have ha : x.coeff l ∈ (annihilatorSum R * II) ^ ((1 - l 0) / 2).toNat := hx l
    have h1 : AddMonoidAlgebra.single _ (x.coeff l) ∈ A := hpow _ ha
    have h2 : (Laurent.tau 0 : Laurent R 1) ^ (l 0 + 2 * (((1 - l 0) / 2).toNat : ℤ)).toNat ∈ A :=
      A.pow_mem hτ _
    have e : Laurent.monomial l (x.coeff l) =
        AddMonoidAlgebra.single (fun _ : Fin 1 => -2 * ((((1 - l 0) / 2).toNat : ℕ) : ℤ))
          (x.coeff l) *
        (Laurent.tau 0 : Laurent R 1) ^ (l 0 + 2 * (((1 - l 0) / 2).toNat : ℤ)).toNat := by
      simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
        AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      apply fun_ext_one
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
      simp only [nsmul_eq_mul, mul_one]
      omega
    rw [e]
    exact A.mul_mem h1 h2

theorem S2 : (firstStage II).S2 := by
  classical
  intro Q hQ
  refine ⟨fun hgood δ => ?_, fun hbad => ?_⟩
  · obtain ⟨x, hx, hxQ⟩ := hgood
    by_cases hδ : 0 ≤ δ 0
    · refine ⟨2, (δ 0).toNat, by norm_num, ?_⟩
      have e : (((δ 0).toNat : ℕ) : ℤ) • (firstStage II).lam + ((2 : ℕ) : ℤ) • δ = 0 := by
        apply fun_ext_one
        simp only [firstStage, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        omega
      rw [e]
      refine ⟨1, ?_, (Ideal.ne_top_iff_one Q).1 hQ.ne_top⟩
      rw [Subalgebra.coe_one, AddMonoidAlgebra.one_def]
      exact Laurent.monomial_isHomogeneousOfDegree _ _
    · refine ⟨2, 0, by norm_num, ?_⟩
      have e : ((0 : ℕ) : ℤ) • (firstStage II).lam + ((2 : ℕ) : ℤ) • δ =
          (((-δ 0).toNat : ℕ) : ℤ) • (firstStage II).lam := by
        apply fun_ext_one
        simp only [firstStage, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        omega
      rw [e]
      refine ⟨x ^ (-δ 0).toNat, ?_, fun h => hxQ (hQ.mem_of_pow_mem _ h)⟩
      rw [SubmonoidClass.coe_pow, eq_monomial hx, Laurent.monomial, AddMonoidAlgebra.single_pow,
        ← natCast_zsmul]
      exact Laurent.monomial_isHomogeneousOfDegree _ _
  · refine ⟨Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0, fun n hn => ?_, by simp [firstStage]⟩
    have hK : annihilatorSum R * II ≤ negIdeal II Q (-2) := by
      by_contra h
      exact hbad ((good_iff II Q).2 h)
    obtain ⟨y, hy, hyQ⟩ := hn
    simp only [Pi.evalAddMonoidHom_apply]
    by_contra hneg
    push Not at hneg
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) + 1 = -n 0 := ⟨(-n 0 - 1).toNat, by omega⟩
    have ha : (y : Laurent R 1).coeff n ∈ (annihilatorSum R * II) ^ ((1 - n 0) / 2).toNat := y.2 n
    have ha2 : (y : Laurent R 1).coeff n ^ 2 ∈ (annihilatorSum R * II) ^ (m + 1) := by
      have h := Submodule.pow_mem_pow _ ha 2
      rw [← pow_mul] at h
      exact Ideal.pow_le_pow_right (by omega) h
    apply hyQ
    have hy2 : y ^ 2 ∈ Q := by
      refine mem_of_mem_negIdeal II (pow_le_negIdeal II Q hK m ha2) _ ?_
      rw [SubmonoidClass.coe_pow]
      conv_lhs => rw [eq_monomial hy]
      rw [Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_pow]
      congr 1
      apply fun_ext_one
      simp only [Pi.smul_apply, nsmul_eq_mul]
      push_cast
      omega
    exact hQ.mem_of_pow_mem _ hy2

theorem S3 : (firstStage II).S3 := by
  intro Q _ hgood
  obtain ⟨u, P, hP, hPu, b, hb, hm, hnot⟩ := exists_generator_of_good II Q hgood
  refine ⟨fun _ => -2, ⟨_, hm⟩, Laurent.monomial_isHomogeneousOfDegree _ _, hnot, P, hP,
    fun y hy => ?_⟩
  show (Laurent.monomial _ (u * b)).coeff _ * y = 0
  rw [coeff_monomial_self, mul_comm u b, mul_assoc, hPu y hy, mul_zero]

private theorem annihilatorSum_not_le [IsNoetherianRing R] [IsReduced R] (x : Ideal R)
    [hxp : x.IsPrime] [IsDomain (Localization.AtPrime x)] : ¬ annihilatorSum R ≤ x := by
  classical
  let k : Ideal R := RingHom.ker (algebraMap R (Localization.AtPrime x))
  have hk : k.IsPrime := RingHom.ker_isPrime _
  have huniq : ∀ P ∈ minimalPrimes R, P ≤ x → P = k := by
    intro P hP hPx
    have hkP : k ≤ P := by
      intro a ha
      obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff x.primeCompl
        (Localization.AtPrime x) a).1 ha
      have hmP : (m : R) ∉ P := fun h => m.2 (hPx h)
      have : (m : R) * a ∈ P := hm ▸ P.zero_mem
      exact (hP.1.1.mem_or_mem this).resolve_left hmP
    exact le_antisymm (hP.2 ⟨hk, bot_le⟩ hkP) hkP
  obtain ⟨P₀, hP₀, hP₀x⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ x)
  have hP₀k : P₀ = k := huniq P₀ hP₀ hP₀x
  let S : Finset (Ideal R) := (minimalPrimes.finite_of_isNoetherianRing R).toFinset.erase P₀
  have hSx : ¬ S.inf id ≤ x := by
    rw [hxp.inf_le']
    rintro ⟨P, hPS, hPx⟩
    obtain ⟨hne, hPm⟩ := Finset.mem_erase.1 hPS
    rw [Set.Finite.mem_toFinset] at hPm
    exact hne ((huniq P hPm hPx).trans hP₀k.symm)
  obtain ⟨u, hu, hux⟩ := SetLike.not_le_iff_exists.1 hSx
  intro hle
  apply hux
  apply hle
  refine Ideal.subset_span ⟨P₀, hP₀, fun y hy => ?_⟩
  have hrad : u * y ∈ (⊥ : Ideal R).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine Submodule.mem_sInf.2 fun P hP => ?_
    by_cases hPe : P = P₀
    · subst hPe
      exact Ideal.mul_mem_left _ _ hy
    · have hPS : P ∈ S := Finset.mem_erase.2 ⟨hPe, (Set.Finite.mem_toFinset _).2 hP⟩
      exact Ideal.mul_mem_right _ _ ((Finset.inf_le (f := id) hPS) hu)
  obtain ⟨n, hn⟩ := hrad
  exact IsReduced.eq_zero _ ⟨n, hn⟩

theorem S4 [IsNoetherianRing R] [IsReduced R] (Z : Set (Ideal R))
    (hZ : ∀ x ∈ Z, ∃ _ : x.IsPrime, IsDomain (Localization.AtPrime x) ∧ ¬ II ≤ x) :
    (firstStage II).S4 Z := by
  intro x hx l hle
  obtain ⟨hxp, hdom, hII⟩ := hZ x hx
  have hI := annihilatorSum_not_le x
  have hK : ¬ annihilatorSum R * II ≤ x := fun h => (hxp.mul_le.1 h).elim hI hII
  exact hK (Ideal.IsPrime.le_of_pow_le hle)

theorem S5 : (firstStage II).S5 := by
  classical
  intro q _ _ j _ l g hg hodd
  obtain rfl : j = 0 := Subsingleton.elim j 0
  obtain ⟨k, hk⟩ := hodd
  have e : firstIdeal II (fun _ => l 0 - 1) = firstIdeal II l := by
    rw [firstIdeal, firstIdeal]
    congr 1
    omega
  have ha : (g : Laurent R 1).coeff l ∈ firstIdeal II (fun _ => l 0 - 1) := by
    rw [e]
    exact g.2 l
  have heq : g = (firstStage II).tauElem 0 * ⟨_, monomial_mem II ha⟩ := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul]
    conv_lhs => rw [eq_monomial hg]
    change _ = Laurent.monomial (Pi.single 0 1) 1 * Laurent.monomial _ _
    simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    apply fun_ext_one
    simp
  rw [heq, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem S7 : (firstStage II).S7 II := by
  classical
  intro q hq hτ hle
  obtain ⟨hqp, -, x, hx, hxq⟩ := hq
  have hx' : (x : Laurent R 1).IsHomogeneousOfDegree (fun _ => (-2 : ℤ)) := hx
  have hc : (x : Laurent R 1).coeff (fun _ => -2) ∈ annihilatorSum R * II := by
    rw [← firstIdeal_neg_two]
    exact x.2 _
  have h0 : (x : Laurent R 1).coeff (fun _ => -2) ∈ II := Ideal.mul_le_right hc
  have h1 : algebraMap R (firstStage II).algebra ((x : Laurent R 1).coeff (fun _ => -2)) ∈ q :=
    Ideal.mem_comap.1 (hle h0)
  have h2 : x * (firstStage II).tauElem 0 ^ 2 =
      algebraMap R (firstStage II).algebra ((x : Laurent R 1).coeff (fun _ => -2)) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, Subalgebra.coe_algebraMap]
    conv_lhs => rw [eq_monomial hx']
    change Laurent.monomial _ _ * (Laurent.monomial (Pi.single 0 1) 1) ^ 2 = _
    simp only [Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
      AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coe_algebraMap,
      Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
    congr 1
    apply fun_ext_one
    simp
  rw [← h2] at h1
  rcases hqp.mem_or_mem h1 with h | h
  · exact hxq h
  · exact hτ 0 (hqp.mem_of_pow_mem _ h)

theorem S8 : (firstStage II).S8 II := by
  intro q hq
  obtain ⟨u, P, hP, hPu, b, hb, hm, hnot⟩ := exists_generator_of_good II q hq.2.2
  refine ⟨b, hb, fun a ha => ?_⟩
  have hua : u * a ∈ firstIdeal II (fun _ => (-2 : ℤ)) := by
    rw [firstIdeal_neg_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨P, hP, hPu⟩) ha
  refine ⟨fun _ => -2, ⟨_, hm⟩, ⟨_, monomial_mem II hua⟩,
    Laurent.monomial_isHomogeneousOfDegree _ _, Laurent.monomial_isHomogeneousOfDegree _ _, hnot, ?_⟩
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Laurent.monomial,
    AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AddMonoidAlgebra.single_mul_single, add_zero]
  congr 1
  ring

end FirstStage

variable {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

theorem isNoetherianRing_isReduced_of_resolutionHypotheses (hX : ResolutionHypotheses d f)
    (U : X.affineOpens) : IsNoetherianRing Γ(X, U) ∧ IsReduced Γ(X, U) := by
  have : LocallyOfFiniteType f := hX.2.2.1
  have : AlgebraicGeometry.IsReduced X := hX.1
  refine ⟨?_, inferInstance⟩
  let : Algebra k Γ(X, U) :=
    ((f.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := by
    have h1 := f.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of k))) U.2 (by simp)
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2
    exact h1.comp h2
  exact Algebra.FiniteType.isNoetherianRing k Γ(X, U)

private theorem exists_pow_mul_eq_zero {A : Type*} [CommRing A] (g w : A) (t : Finset A)
    (h : ∀ y ∈ t, ∃ n : ℕ, g ^ n * (w * y) = 0) : ∃ N : ℕ, ∀ y ∈ t, g ^ N * (w * y) = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a t ha ih =>
    obtain ⟨N, hN⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    obtain ⟨n, hn⟩ := h a (Finset.mem_insert_self a t)
    refine ⟨n + N, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [pow_add, mul_comm (g ^ n) (g ^ N), mul_assoc, hn, mul_zero]
    · rw [pow_add, mul_assoc, hN y hy, mul_zero]

private theorem map_annihilatorSum_away {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] (g : A) [IsLocalization.Away g B] :
    (annihilatorSum A).map (algebraMap A B) = annihilatorSum B := by
  classical
  have hmin : ∀ Q : Ideal B, Q ∈ minimalPrimes B ↔ Q.comap (algebraMap A B) ∈ minimalPrimes A := by
    intro Q
    have e : minimalPrimes B = ((⊥ : Ideal A).map (algebraMap A B)).minimalPrimes := by
      rw [Ideal.map_bot]
    rw [e, IsLocalization.minimalPrimes_map (Submonoid.powers g) B]
    rfl
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, annihilatorSum, Ideal.span_le]
    rintro u ⟨P, hP, hPu⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have hPp : P.IsPrime := hP.1.1
    by_cases hg : g ∈ P
    · have h0 : algebraMap A B u = 0 := by
        have h1 : algebraMap A B u * algebraMap A B g = 0 := by
          rw [← map_mul, hPu g hg, map_zero]
        exact (IsUnit.mul_left_eq_zero (IsLocalization.Away.algebraMap_isUnit g)).1 h1
      rw [h0]
      exact Ideal.zero_mem _
    · have hdisj : Disjoint (Submonoid.powers g : Set A) (P : Set A) := by
        refine Set.disjoint_left.2 fun z hz hzP => ?_
        obtain ⟨n, rfl⟩ := hz
        exact hg (hPp.mem_of_pow_mem n hzP)
      refine Ideal.subset_span ⟨P.map (algebraMap A B), ?_, fun z hz => ?_⟩
      · rw [hmin]
        have := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) B hPp hdisj
        rw [Ideal.under] at this
        rw [this]
        exact hP
      · obtain ⟨⟨p, m⟩, hpm⟩ :=
          (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) B).1 hz
        have h1 : algebraMap A B u * z * algebraMap A B m = 0 := by
          rw [mul_assoc, hpm, ← map_mul, hPu _ p.2, map_zero]
        exact (IsUnit.mul_left_eq_zero (IsLocalization.map_units B m)).1 h1
  · rw [annihilatorSum, Ideal.span_le]
    rintro v ⟨Q, hQ, hQv⟩
    rw [SetLike.mem_coe]
    set P := Q.comap (algebraMap A B) with hPdef
    have hP : P ∈ minimalPrimes A := (hmin Q).1 hQ
    obtain ⟨⟨w, m⟩, hwm⟩ := IsLocalization.surj (Submonoid.powers g) v
    have hzero : ∀ y ∈ P, ∃ n : ℕ, g ^ n * (w * y) = 0 := by
      intro y hy
      have h1 : algebraMap A B (w * y) = 0 := by
        rw [map_mul, ← hwm, mul_comm v, mul_assoc, hQv _ hy, mul_zero]
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) B _).1 h1
      exact ⟨n, hn⟩
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian P : P.FG)
    obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero g w s fun y hy => hzero y (hs ▸ Ideal.subset_span hy)
    have hNP : ∀ y ∈ P, g ^ N * (w * y) = 0 := by
      intro y hy
      rw [← hs] at hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hN y hy
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add, mul_add, ha, hb, add_zero]
      | smul c a _ ha =>
        rw [smul_eq_mul, mul_left_comm w c, mul_left_comm, ha, mul_zero]
    have hu : g ^ N * w ∈ annihilatorSum A :=
      Ideal.subset_span ⟨P, hP, fun y hy => by rw [mul_assoc]; exact hNP y hy⟩
    have hunit : IsUnit (algebraMap A B (g ^ N * (m : A))) :=
      IsLocalization.map_units B (⟨g ^ N * m, Submonoid.mul_mem _ (Submonoid.pow_mem _
        (Submonoid.mem_powers g) N) m.2⟩ : Submonoid.powers g)
    rw [← Ideal.unit_mul_mem_iff_mem _ hunit]
    have e : algebraMap A B (g ^ N * (m : A)) * v = algebraMap A B (g ^ N * w) := by
      rw [map_mul, map_mul, ← hwm]
      ring
    rw [e]
    exact Ideal.mem_map_of_mem _ hu

theorem map_firstIdeal_basicOpen (hX : ResolutionHypotheses d f) (II : X.IdealSheafData)
    (U : X.affineOpens) (g : Γ(X, U)) (c : Fin 1 → ℤ) :
    (firstIdeal (II.ideal U) c).map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom =
      firstIdeal (II.ideal (X.affineBasicOpen g)) c := by
  have := (isNoetherianRing_isReduced_of_resolutionHypotheses f hX U).1
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := U.2.isLocalization_basicOpen g
  rw [firstIdeal, firstIdeal, Ideal.map_pow, Ideal.map_mul, II.map_ideal_basicOpen U g]
  congr 2
  exact map_annihilatorSum_away g

def firstStageOn (hX : ResolutionHypotheses d f) (II : X.IdealSheafData) : Stage X where
  r := 1
  J c :=
    { ideal := fun U => firstIdeal (II.ideal U) c
      map_ideal_basicOpen := fun U g => map_firstIdeal_basicOpen f hX II U g c }
  J_eq_top c hc := by
    refine Scheme.IdealSheafData.ext (funext fun U => ?_)
    rw [Scheme.IdealSheafData.ideal_top]
    exact firstIdeal_eq_top _ c hc
  J_mul c c' U := firstIdeal_mul _ c c'
  lam := fun _ => -2
  lam_ne := fun h => by
    have := congrFun h 0
    simp at this

theorem firstStageOn_affine (hX : ResolutionHypotheses d f) (II : X.IdealSheafData)
    (U : X.affineOpens) : (firstStageOn f hX II).affine U = firstStage (II.ideal U) :=
  rfl

theorem firstStageOn_S4 {p : ℕ} [Fact p.Prime] [CharP k p] (hX : ResolutionHypotheses d f)
    {U₀ : Set X} {II : X.IdealSheafData} (h : StageHypotheses U₀ II) (U : X.affineOpens) :
    ((firstStageOn f hX II).affine U).S4 (primesIn U₀ U) := by
  obtain ⟨hN, hR⟩ := isNoetherianRing_isReduced_of_resolutionHypotheses f hX U
  rw [firstStageOn_affine]
  refine FirstStage.S4 (II.ideal U) (primesIn U₀ U) ?_
  rintro _ ⟨x, hxU₀, rfl⟩
  have := U.2.isLocalization_stalk x
  refine ⟨inferInstance, ?_, ?_⟩
  · haveI : IsRegularLocalRing (X.presheaf.stalk (x : X)) := h.regular _ hxU₀
    have : CharP (X.presheaf.stalk (x : X)) p :=
      charP_of_injective_ringHom
        (f := (algebraMap Γ(X, U) (X.presheaf.stalk (x : X))).comp (baseRingHom f U))
        (RingHom.injective _) p
    have := IsRegularLocalRing.isDomain_of_charP (X.presheaf.stalk (x : X)) p
    let e := IsLocalization.algEquiv (U.2.primeIdealOf x).asIdeal.primeCompl
      (Localization.AtPrime (U.2.primeIdealOf x).asIdeal) (X.presheaf.stalk (x : X))
    exact Function.Injective.isDomain e.toRingEquiv.toRingHom e.toRingEquiv.injective
  · intro hle
    apply h.not_mem_support _ hxU₀
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem x.2, Scheme.mem_zeroLocus_iff]
    intro g hg hxg
    have h1 : algebraMap Γ(X, U) (X.presheaf.stalk (x : X)) g ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk (x : X)) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).2 (hle hg)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
    exact h1 ((Scheme.mem_basicOpen' X g x).1 hxg)

end LargeCharacteristic

end
