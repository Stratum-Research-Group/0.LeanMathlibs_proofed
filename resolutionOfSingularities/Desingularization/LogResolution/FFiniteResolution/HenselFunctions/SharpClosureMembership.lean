import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CompositeJacobian

open MvPolynomial Filter Topology Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (x x' : ι → F) {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hx' : ∀ i, ‖x' i‖ ≤ 1) (hd : ∀ i, ‖x i - x' i‖ ≤ R) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, x' i‖ ≤ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hR
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j * ∏ i ∈ s, x i - x' j * ∏ i ∈ s, x' i =
        x j * (∏ i ∈ s, x i - ∏ i ∈ s, x' i) + (x j - x' j) * ∏ i ∈ s, x' i := by ring
    have hp : ‖∏ i ∈ s, x' i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hx' i
    rw [e]
    refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le ?_ ?_
    · simpa using Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_mul_le_of_le (hx j) ih zero_le_one
    · simpa using Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_mul_le_of_le (hd j) hp hR

private lemma norm_det_sub_det_le {n : ℕ} (M M' : Matrix (Fin n) (Fin n) F) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i j, ‖M i j‖ ≤ 1) (h' : ∀ i j, ‖M' i j‖ ≤ 1) (hd : ∀ i j, ‖M i j - M' i j‖ ≤ R) :
    ‖M.det - M'.det‖ ≤ R := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_sum_le_of_le _ _ hR fun σ _ => ?_
  have hp := norm_prod_sub_prod_le Finset.univ (fun i => M (σ i) i) (fun i => M' (σ i) i) hR (fun i => h _ _)
    (fun i => h' _ _) (fun i => hd _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  all_goals first | (rw [one_smul, one_smul]; exact hp) | (simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_sub_neg, norm_sub_rev] at *; exact hp)

private lemma det_eq_det_submatrix_castSucc_of_last {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hc : ∀ i : Fin n, M i.castSucc (Fin.last n) = 0) (hl : M (Fin.last n) (Fin.last n) = 1) :
    M.det = (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_column M (Fin.last n), Fin.sum_univ_castSucc]
  simp only [hc, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, hl, mul_one, Fin.succAbove_last,
    Fin.val_last]
  rw [← two_mul, pow_mul]; simp

private lemma norm_natCast_le_one (k : ℕ) : ‖(k : F)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one).1 inferInstance k

private lemma norm_prod_pow_le_pow_degree {n : ℕ} (x : Fin n → F) {R : ℝ} (hx : ∀ i, ‖x i‖ ≤ R) (d : Fin n →₀ ℕ) :
    ‖∏ i, x i ^ d i‖ ≤ R ^ (∑ b, d b) := TaylorHom.norm_monomialValue_le x R hx d

private lemma norm_tsum_partialDeriv_sub_coeff_single_le [CompleteSpace F] {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {n : ℕ} (a : (Fin n →₀ ℕ) → F)
    (ha : ∀ d, ‖a d‖ ≤ 1) (x : Fin n → F) (hx : ∀ i, ‖x i‖ ≤ R) (i : Fin n) :
    ‖(∑' d : Fin n →₀ ℕ, (a d * (d i : F)) * ∏ i', x i' ^ ((d - Finsupp.single i 1 : Fin n →₀ ℕ) i')) -
      a (Finsupp.single i 1)‖ ≤ R := by
  classical
  set e : Fin n →₀ ℕ := Finsupp.single i 1
  have hb : ∀ d : Fin n →₀ ℕ, ‖(a d * (d i : F)) * ∏ i', x i' ^ ((d - e) i')‖ ≤ R ^ (∑ b, (d - e) b) := fun d => by
    have := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_mul_le_of_le (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_mul_le_of_le (ha d) (norm_natCast_le_one (d i)) zero_le_one) (norm_prod_pow_le_pow_degree x hx (d - e)) (by norm_num)
    simpa using this
  have hdeg : ∀ d : Fin n →₀ ℕ, ∑ b, d b ≤ ∑ b, (d - e) b + 1 := fun d => by
    have h1 : ∀ b, d b ≤ (d - e) b + e b := fun b => by rw [Finsupp.tsub_apply]; exact le_tsub_add
    have h2 : ∑ b, e b = 1 := by simp [e, Finsupp.single_apply]
    calc ∑ b, d b ≤ ∑ b, ((d - e) b + e b) := Finset.sum_le_sum fun b _ => h1 b
      _ = ∑ b, (d - e) b + 1 := by rw [Finset.sum_add_distrib, h2]
  have hb2 : ∀ d : Fin n →₀ ℕ, ‖(a d * (d i : F)) * ∏ i', x i' ^ ((d - e) i')‖ ≤ R ^ (∑ b, d b) * R⁻¹ := fun d => by
    refine (hb d).trans ?_
    rw [le_mul_inv_iff₀ hR0, ← pow_succ]
    exact pow_le_pow_of_le_one hR0.le hR1.le (hdeg d)
  have hsum : Summable fun d : Fin n →₀ ℕ => (a d * (d i : F)) * ∏ i', x i' ^ ((d - e) i') := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    have h1 : Tendsto (fun d : Fin n →₀ ℕ => R ^ (∑ b, d b) * R⁻¹) cofinite (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hR0.le hR1).comp (TaylorHom.tendsto_sum_degree_cofinite_atTop n)).mul_const R⁻¹
      simpa using this
    exact squeeze_zero_norm hb2 h1
  have hs := (hsum.hasSum.sub (hasSum_ite_eq e (a e))).tsum_eq
  rw [← hs]
  refine TaylorHom.norm_tsum_le_of_forall_le _ R hR0.le fun d => ?_
  by_cases hde : d = e
  · subst hde; simpa [e] using hR0.le
  · rw [if_neg hde, sub_zero]
    by_cases hdi : d i = 0
    · simp [hdi]; exact hR0.le
    · refine (hb d).trans (pow_le_of_le_one hR0.le hR1.le ?_)
      intro hz
      have h0 : d - e = 0 := Finsupp.ext fun b => by
        have := (Finset.sum_eq_zero_iff.1 hz) b (Finset.mem_univ _); simpa using this
      have hle : d ≤ e := tsub_eq_zero_iff_le.1 h0
      apply hde
      ext b
      have := hle b
      by_cases hb : b = i
      · subst hb; simp [e] at this ⊢; omega
      · simp [e, Ne.symm hb] at this ⊢; omega
end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

private lemma norm_add_sum_mul_sub_add_sum_mul_le {R : ℝ} {r : ℕ} (p p' : F) (q q' s s' : Fin r → F) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hp : ‖p - p'‖ ≤ R) (hq : ∀ l, ‖q l - q' l‖ ≤ R) (hq1 : ∀ l, ‖q' l‖ ≤ 1)
    (hs : ∀ l, ‖s l - s' l‖ ≤ R) (hs1 : ∀ l, ‖s' l‖ ≤ 1) :
    ‖(p + ∑ l, q l * s l) - (p' + ∑ l, q' l * s' l)‖ ≤ R := by
  have e : (p + ∑ l, q l * s l) - (p' + ∑ l, q' l * s' l) =
      (p - p') + ∑ l, (q l * (s l - s' l) + (q l - q' l) * s' l) := by
    have : ∀ l, q l * (s l - s' l) + (q l - q' l) * s' l = q l * s l - q' l * s' l := fun l => by ring
    simp only [this, Finset.sum_sub_distrib]; ring
  rw [e]
  refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le hp (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_sum_le_of_le _ _ hR0 fun l _ => Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le ?_ ?_)
  · have hq1' : ‖q l‖ ≤ 1 := by
      have : q l = (q l - q' l) + q' l := by ring
      rw [this]; exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le ((hq l).trans hR1) (hq1 l)
    simpa using Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_mul_le_of_le hq1' (hs l) zero_le_one
  · simpa using Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_mul_le_of_le (hq l) (hs1 l) hR0

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}

noncomputable def compositeJacobian (P : HenselianFunctions.ImplicitPresentation κ I) (π : A →+* F) (y : Fin P.m → F) : Matrix (Fin P.m) (Fin P.m) F :=
  Matrix.of fun j a =>
    eval₂ π (Sum.elim y (P.seriesValue π y)) (pderiv (Sum.inl a) (P.G j)) +
      ∑ l : Fin P.r, eval₂ π (Sum.elim y (P.seriesValue π y)) (pderiv (Sum.inr l) (P.G j)) *
        ∑ i : Fin (P.n l), if P.arg l i = a then
          ∑' d : Fin (P.n l) →₀ ℕ, (π (algebraMap κ A (P.φ l d)) * (d i : F)) *
            ∏ i', y (P.arg l i') ^ ((d - Finsupp.single i 1 : Fin (P.n l) →₀ ℕ) i')
        else 0

private theorem det_compositeJacobian_ne_zero [CompleteSpace F] (P : HenselianFunctions.ImplicitPresentation κ I) (π : A →+* F) (hπ : IsAdmissible I π) (y : Fin P.m → F)
    (hy : ∀ a, ‖y a - π (P.y₀ a)‖ < 1) : (compositeJacobian P π y).det ≠ 0 := by
  classical
  obtain ⟨R, hRa, hR1, hRc⟩ := exists_half_le_lt_one_forall_le
    (fun s : (Σ l : Fin P.r, Fin (P.n l)) ⊕ Fin P.m => Sum.elim (fun li : (Σ l : Fin P.r, Fin (P.n l)) =>
      ‖π (P.y₀ (P.arg li.1 li.2))‖) (fun a => ‖y a - π (P.y₀ a)‖) s)
    (fun s => by
      rcases s with ⟨l, i⟩ | a
      · exact hπ.2 _ (P.harg l i)
      · exact hy a)
  have hR0 : 0 < R := by linarith
  have harg : ∀ l i, ‖π (P.y₀ (P.arg l i))‖ ≤ R := fun l i => hRc (Sum.inl ⟨l, i⟩)
  have hyc : ‖y - fun a => π (P.y₀ a)‖ ≤ R :=
    (pi_norm_le_iff_of_nonneg hR0.le).2 fun a => by simpa using hRc (Sum.inr a)
  have hyarg : ∀ l i, ‖y (P.arg l i)‖ ≤ R := fun l i => by
    have : y (P.arg l i) = (y (P.arg l i) - π (P.y₀ (P.arg l i))) + π (P.y₀ (P.arg l i)) := by ring
    rw [this]; exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le (by simpa using hRc (Sum.inr (P.arg l i))) (harg l i)
  have hpoly : ∀ Q, ‖eval₂ π (Sum.elim y (P.seriesValue π y)) Q - π (aeval (residuePoint P) Q)‖ ≤ R := fun Q =>
    (isGoodOnBall_eval₂_seriesValue P π hπ hR0 hR1 harg Q).2.2.1 y hyc
  have hD : ∀ (l : Fin P.r) (a : Fin P.m), ‖(∑ i : Fin (P.n l), if P.arg l i = a then
          ∑' d : Fin (P.n l) →₀ ℕ, (π (algebraMap κ A (P.φ l d)) * (d i : F)) *
            ∏ i', y (P.arg l i') ^ ((d - Finsupp.single i 1 : Fin (P.n l) →₀ ℕ) i')
        else 0) - π (linearCoeff P a l)‖ ≤ R := fun l a => by
    simp only [linearCoeff, map_sum, apply_ite π, map_zero, ← Finset.sum_sub_distrib]
    refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_sum_le_of_le _ _ hR0.le fun i _ => ?_
    split_ifs
    · exact norm_tsum_partialDeriv_sub_coeff_single_le hR0 hR1 (fun d => π (algebraMap κ A (P.φ l d))) (fun d => hπ.1 _) (fun i' => y (P.arg l i'))
        (hyarg l) i
    · simpa using hR0.le
  let M : Matrix (Fin P.m) (Fin P.m) A := Matrix.of fun j a => residualDerivative P a (P.G j)
  have hent : ∀ j a, ‖compositeJacobian P π y j a - π.mapMatrix M j a‖ ≤ R := fun j a => by
    simp only [compositeJacobian, M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, residualDerivative, map_add, map_sum, map_mul]
    exact norm_add_sum_mul_sub_add_sum_mul_le _ _ _ _ _ _ hR0.le hR1.le (hpoly _) (fun l => hpoly _) (fun l => hπ.1 _) (fun l => hD l a)
      (fun l => hπ.1 _)
  have hM1 : ∀ j a, ‖π.mapMatrix M j a‖ ≤ 1 := fun j a => hπ.1 _
  have hJ1 : ∀ j a, ‖compositeJacobian P π y j a‖ ≤ 1 := fun j a => by
    have : compositeJacobian P π y j a = (compositeJacobian P π y j a - π.mapMatrix M j a) + π.mapMatrix M j a := by ring
    rw [this]; exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le ((hent j a).trans hR1.le) (hM1 j a)
  have hdd := norm_det_sub_det_le _ _ hR0.le hJ1 hM1 hent
  obtain ⟨u, hu⟩ := P.hJ
  have hu' : u * M.det - 1 ∈ I := hu
  have hdet : (π.mapMatrix M).det = π M.det := (RingHom.map_det π M).symm
  have hdet1 : 1 ≤ ‖(π.mapMatrix M).det‖ := by
    have h1 := one_le_norm_of_norm_sub_one_lt_one (x := π u * π M.det) (by
      have := hπ.2 _ hu'; simpa using this)
    rw [norm_mul] at h1
    rw [hdet]; nlinarith [hπ.1 u, norm_nonneg (π M.det)]
  intro h0
  rw [h0, zero_sub, norm_neg] at hdd
  linarith
end

section
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]

private theorem exists_isSolutionAt_mem_closure (κ : Subfield Ω) (L : Subfield Ω) (A : Subring Ω) [Algebra κ A]
    (hAL : ∀ a ∈ A, a ∈ L) (I : Ideal A) (hadm : IsAdmissible I A.subtype) (P : ImplicitPresentation κ I) :
    ∃ y : Fin P.m → Ω, P.IsSolutionAt A.subtype y ∧ (∀ a, y a ∈ closure (L : Set Ω)) ∧
      ∀ Q : MvPolynomial (Fin P.m ⊕ Fin P.r) A,
        eval₂ A.subtype (Sum.elim y (P.seriesValue A.subtype y)) Q ∈ closure (L : Set Ω) := by
  set K := L.topologicalClosure
  have : CompleteSpace K := (L.isClosed_topologicalClosure).completeSpace_coe
  have hAK : ∀ a : A, A.subtype a ∈ K := fun a => L.le_topologicalClosure (hAL a a.2)
  let ιK : A →+* K := A.subtype.codRestrict K hAK
  have hadmK : IsAdmissible I ιK := ⟨fun a => hadm.1 a, fun a ha => hadm.2 a ha⟩
  obtain ⟨y', hy', -⟩ := existsUnique_isSolutionAt_of_isAdmissible P ιK hadmK
  let y : Fin P.m → Ω := fun a => (y' a : Ω)
  have hce : Topology.IsClosedEmbedding (K.subtype : K → Ω) :=
    (L.isClosed_topologicalClosure).isClosedEmbedding_subtypeVal
  have hphi : ∀ l, K.subtype (P.seriesValue ιK y' l) = P.seriesValue A.subtype y l := fun l => by
    unfold ImplicitPresentation.seriesValue
    refine (hce.map_tsum _).trans (tsum_congr fun d => ?_)
    simp [y, ιK]
  have heval : ∀ Q : MvPolynomial (Fin P.m ⊕ Fin P.r) A,
      K.subtype (eval₂ ιK (Sum.elim y' (P.seriesValue ιK y')) Q) = eval₂ A.subtype (Sum.elim y (P.seriesValue A.subtype y)) Q :=
    fun Q => by
      refine (eval₂_comp_left K.subtype ιK (Sum.elim y' (P.seriesValue ιK y')) Q).trans ?_
      congr 1
      funext s
      rcases s with a | l
      · rfl
      · exact hphi l
  refine ⟨y, ⟨fun j => ?_, fun a => ?_⟩, fun a => (y' a).2, fun Q => ?_⟩
  · rw [← heval, hy'.1 j, map_zero]
  · exact hy'.2 a
  · rw [← heval]; exact (eval₂ ιK (Sum.elim y' (P.seriesValue ιK y')) Q).2
end

section
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

private lemma sumMap_castSucc_id_injective (m r : ℕ) : Function.Injective (Sum.map (Fin.castSucc : Fin m → Fin (m + 1)) (id : Fin r → Fin r)) :=
  (Fin.castSucc_injective m).sumMap Function.injective_id

private lemma pderiv_inl_castSucc_rename {R : Type*} [CommRing R] {m r : ℕ} (a : Fin m) (p : MvPolynomial (Fin m ⊕ Fin r) R) :
    pderiv (Sum.inl a.castSucc) (rename (Sum.map Fin.castSucc id) p) =
      rename (Sum.map Fin.castSucc id) (pderiv (Sum.inl a) p) :=
  pderiv_rename (sumMap_castSucc_id_injective m r) (Sum.inl a) p

private lemma pderiv_inr_rename_castSucc {R : Type*} [CommRing R] {m r : ℕ} (l : Fin r) (p : MvPolynomial (Fin m ⊕ Fin r) R) :
    pderiv (Sum.inr l) (rename (Sum.map (Fin.castSucc : Fin m → Fin (m + 1)) id) p) =
      rename (Sum.map Fin.castSucc id) (pderiv (Sum.inr l) p) :=
  pderiv_rename (sumMap_castSucc_id_injective m r) (Sum.inr l) p

private lemma pderiv_last_rename_castSucc_eq_zero {R : Type*} [CommRing R] {m r : ℕ} (p : MvPolynomial (Fin m ⊕ Fin r) R) :
    pderiv (Sum.inl (Fin.last m)) (rename (Sum.map (Fin.castSucc : Fin m → Fin (m + 1)) (id : Fin r → Fin r)) p) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  have := vars_rename (Sum.map (Fin.castSucc : Fin m → Fin (m + 1)) (id : Fin r → Fin r)) p h
  rcases Finset.mem_image.1 this with ⟨s, -, hs⟩
  rcases s with a | l
  · exact (Fin.castSucc_lt_last a).ne (Sum.inl_injective hs)
  · exact Sum.inl_ne_inr hs.symm

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]

noncomputable abbrev augmentedSystem (κ L : Subfield Ω) (A : Subring Ω) [Algebra κ A] (hAL : ∀ a ∈ A, a ∈ L) (I : Ideal A)
    (P : ImplicitPresentation κ I) (z : MvPolynomial (Fin P.m ⊕ Fin P.r) A) : PowerSeriesSystem κ L where
  m := P.m + 1
  r := P.r
  n := P.n
  arg l i := (P.arg l i).castSucc
  φ := P.φ
  G := Fin.snoc (α := fun _ => MvPolynomial (Fin (P.m + 1) ⊕ Fin P.r) L)
    (fun j => rename (Sum.map Fin.castSucc id) (map (A.subtype.codRestrict L fun a => hAL a a.2) (P.G j)))
    (X (Sum.inl (Fin.last P.m)) - rename (Sum.map Fin.castSucc id) (map (A.subtype.codRestrict L fun a => hAL a a.2) z))

theorem apply_subtype_mem_sharpClosure (κ L : Subfield Ω) (A : Subring Ω) [Algebra κ A]
    (halg : ∀ c : κ, ((algebraMap κ A c : A) : Ω) = c) (hAL : ∀ a ∈ A, a ∈ L) (hA1 : ∀ a ∈ A, ‖a‖ ≤ 1)
    (I : Ideal A) (hI : ∀ a ∈ I, ‖(a : Ω)‖ < 1) (f : (A →+* Ω) → Ω) (a₀ : A) (hf : IsPresentedFunctionWithResidue κ I f a₀) :
    f A.subtype ∈ sharpClosure κ L := by
  classical
  have hadm : IsAdmissible I A.subtype := ⟨fun a => hA1 a a.2, fun a ha => hI a ha⟩
  obtain ⟨P, z, -, hfz⟩ := hf
  obtain ⟨y, hsol, hyL, hQL⟩ := exists_isSolutionAt_mem_closure κ L A hAL I hadm P
  have hfv := hfz _ hadm y hsol
  set incL : A →+* L := A.subtype.codRestrict L fun a => hAL a a.2 with hincL
  set w := eval₂ A.subtype (Sum.elim y (P.seriesValue A.subtype y)) z with hw
  let Y : Fin (P.m + 1) → Ω := Fin.snoc (α := fun _ => Ω) y w
  have hYc : ∀ a : Fin P.m, Y a.castSucc = y a := fun a => Fin.snoc_castSucc (α := fun _ => Ω) _ _ _
  have hYl : Y (Fin.last P.m) = w := Fin.snoc_last (α := fun _ => Ω) _ _
  have hphiS : ∀ l, (augmentedSystem κ L A hAL I P z).seriesValue Y l = P.seriesValue A.subtype y l := fun l => by
    simp only [PowerSeriesSystem.seriesValue, ImplicitPresentation.seriesValue, augmentedSystem, hYc, Subring.coe_subtype, halg]
  have helim : (Sum.elim Y ((augmentedSystem κ L A hAL I P z).seriesValue Y)) ∘ Sum.map Fin.castSucc id = Sum.elim y (P.seriesValue A.subtype y) := by
    funext s; rcases s with a | l
    · simp [hYc]
    · show Sum.elim Y _ (Sum.inr l) = Sum.elim y _ (Sum.inr l)
      simp only [Sum.elim_inr]; exact hphiS l
  have hcomp : L.subtype.comp incL = A.subtype := RingHom.ext fun a => rfl
  have hev : ∀ Q : MvPolynomial (Fin P.m ⊕ Fin P.r) A, eval₂ L.subtype (Sum.elim Y ((augmentedSystem κ L A hAL I P z).seriesValue Y))
      (rename (Sum.map Fin.castSucc id) (map incL Q)) = eval₂ A.subtype (Sum.elim y (P.seriesValue A.subtype y)) Q := by
    intro Q; rw [eval₂_rename, eval₂_map, hcomp, helim]
  have hG : ∀ j : Fin P.m, (augmentedSystem κ L A hAL I P z).G j.castSucc = rename (Sum.map Fin.castSucc id) (map incL (P.G j)) := fun j => by
    simp [augmentedSystem, incL]
  have hGl : (augmentedSystem κ L A hAL I P z).G (Fin.last P.m) = X (Sum.inl (Fin.last P.m)) - rename (Sum.map Fin.castSucc id) (map incL z) := by
    simp [augmentedSystem, incL]
  have hne : ∀ b : Fin P.m, (b.castSucc = Fin.last P.m) ↔ False :=
    fun b => ⟨fun h => (Fin.castSucc_lt_last b).ne h, False.elim⟩
  have hj1 : ∀ j a : Fin P.m, (augmentedSystem κ L A hAL I P z).jacobian Y j.castSucc a.castSucc = compositeJacobian P A.subtype y j a := fun j a => by
    rw [PowerSeriesSystem.jacobian, Matrix.of_apply, hG, pderiv_inl_castSucc_rename, pderiv_map, hev]
    simp only [pderiv_inr_rename_castSucc, pderiv_map, hev, Fin.castSucc_inj, hYc, compositeJacobian, Matrix.of_apply, Subring.coe_subtype, halg]
  have hcol : ∀ j : Fin P.m, (augmentedSystem κ L A hAL I P z).jacobian Y j.castSucc (Fin.last P.m) = 0 := fun j => by
    rw [PowerSeriesSystem.jacobian, Matrix.of_apply, hG, pderiv_last_rename_castSucc_eq_zero, eval₂_zero, zero_add]
    simp [hne]
  have hlast : (augmentedSystem κ L A hAL I P z).jacobian Y (Fin.last P.m) (Fin.last P.m) = 1 := by
    rw [PowerSeriesSystem.jacobian, Matrix.of_apply, hGl, map_sub, pderiv_X_self, pderiv_last_rename_castSucc_eq_zero, sub_zero, eval₂_one]
    simp [hne]
  have hdet : ((augmentedSystem κ L A hAL I P z).jacobian Y).det ≠ 0 := by
    have e := det_eq_det_submatrix_castSucc_of_last (n := P.m) ((augmentedSystem κ L A hAL I P z).jacobian Y) hcol hlast
    have e2 : ((augmentedSystem κ L A hAL I P z).jacobian Y).submatrix Fin.castSucc Fin.castSucc = compositeJacobian P A.subtype y := by
      ext j a; exact hj1 j a
    rw [e, e2]
    exact det_compositeJacobian_ne_zero P A.subtype hadm y hsol.2
  refine ⟨augmentedSystem κ L A hAL I P z, Y, Fin.last P.m, ⟨fun j => ?_, fun l i => ?_, fun j => ?_, hdet⟩, hfv.trans hYl.symm⟩
  · induction j using Fin.lastCases with
    | last => rw [hYl]; exact hQL z
    | cast a => rw [hYc]; exact hyL a
  · show ‖Y (P.arg l i).castSucc‖ < 1
    rw [hYc]
    have e : y (P.arg l i) = (y (P.arg l i) - A.subtype (P.y₀ (P.arg l i))) + A.subtype (P.y₀ (P.arg l i)) := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hsol.2 _) (hI _ (P.harg l i)))
  · induction j using Fin.lastCases with
    | last => rw [hGl, eval₂_sub, eval₂_X, hev]; simp [hYl, hw]
    | cast a => rw [hG, hev]; exact hsol.1 a
end

section
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]

def normLtOneIdeal (A : Subring Ω) (hA1 : ∀ a ∈ A, ‖a‖ ≤ 1) : Ideal A where
  carrier := {a | ‖(a : Ω)‖ < 1}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ‖(a : Ω) + (b : Ω)‖ < 1
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  smul_mem' c a ha := by
    show ‖((c * a : A) : Ω)‖ < 1
    rw [Subring.coe_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hA1 c c.2)) ha
end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CompositeJacobian
