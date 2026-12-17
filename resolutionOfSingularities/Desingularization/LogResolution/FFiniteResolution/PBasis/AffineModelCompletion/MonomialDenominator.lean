import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization

universe u

section
variable {Ω : Type u} [Field Ω] {κ : Subfield Ω} (S : Subalgebra κ Ω) {r : ℕ} (x : Fin r → Ω)

theorem isUnitMulLaurentMonomial_one : IsUnitMulLaurentMonomial (S : Set Ω) x 1 :=
  ⟨1, S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem, fun _ => 0, by simp⟩

theorem isUnitMulLaurentMonomial_mul (hx : ∀ i, x i ≠ 0) {a b : Ω} (ha : IsUnitMulLaurentMonomial (S : Set Ω) x a) (hb : IsUnitMulLaurentMonomial (S : Set Ω) x b) :
    IsUnitMulLaurentMonomial (S : Set Ω) x (a * b) := by
  obtain ⟨g, hg, hg0, hgi, e, rfl⟩ := ha
  obtain ⟨h, hh, hh0, hhi, f, rfl⟩ := hb
  refine ⟨g * h, S.mul_mem hg hh, mul_ne_zero hg0 hh0, by rw [mul_inv]; exact S.mul_mem hgi hhi, e + f, ?_⟩
  simp_rw [Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]
  ring

theorem isUnitMulLaurentMonomial_inv {a : Ω} (ha : IsUnitMulLaurentMonomial (S : Set Ω) x a) : IsUnitMulLaurentMonomial (S : Set Ω) x a⁻¹ := by
  obtain ⟨g, hg, hg0, hgi, e, rfl⟩ := ha
  refine ⟨g⁻¹, hgi, inv_ne_zero hg0, by rw [inv_inv]; exact hg, -e, ?_⟩
  simp_rw [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, mul_inv]

theorem isUnitMulLaurentMonomial_pow (hx : ∀ i, x i ≠ 0) {a : Ω} (ha : IsUnitMulLaurentMonomial (S : Set Ω) x a) (n : ℕ) :
    IsUnitMulLaurentMonomial (S : Set Ω) x (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitMulLaurentMonomial_one S x
  | succ n ih => rw [pow_succ]; exact isUnitMulLaurentMonomial_mul S x hx ih ha

end

variable (p : ℕ) [Fact p.Prime]

theorem existsMonomialDenominator : ExistsMonomialDenominator.{u} p := by
  intro Ω _ _ _ w _ κ₁ L₁ _ _ _ S n r t τ x htS hxS hx0 _ htb A₀ _ hA₀S htA j hjA hj0 hjmono hjτ hCmono
  classical
  have pMon_mem : ∀ (X : Subalgebra κ₁ Ω) (s : Fin n → Ω), (∀ i, s i ∈ X) → ∀ I, pMonomial p s I ∈ X := by
    intro X s hs I; exact X.prod_mem (fun i _ => X.pow_mem (hs i) _)
  have hA0S : ∀ y ∈ A₀, y ∈ S := fun y hy => hA₀S hy
  have hUS : ∀ I, pMonomial p (fun i => ((τ i : L₁) : Ω)) I ∈ S := pMon_mem S _ (fun i => (htS i).2)
  have hTA : ∀ J, pMonomial p (fun i => ((t i : L₁) : Ω)) J ∈ A₀ := pMon_mem A₀ _ (fun i => (htA i).1)
  choose C hCS hC using fun I => (htb (pMonomial p (fun i => ((τ i : L₁) : Ω)) I) (hUS I)).exists
  let Cm : Matrix (Fin n → Fin p) (Fin n → Fin p) Ω := Matrix.of fun I J => C I J
  have hδ : IsUnitMulLaurentMonomial (S : Set Ω) x Cm.det := hCmono Cm (fun I J => hCS I J) (fun I => hC I)
  choose E hEA hE using fun J => hjτ (pMonomial p (fun i => ((t i : L₁) : Ω)) J) (hTA J)
  let Em : Matrix (Fin n → Fin p) (Fin n → Fin p) Ω := Matrix.of fun J I => E J I
  have key : Em * Cm = Matrix.diagonal (fun _ => j) := by
    ext J K
    have hf : j ^ p * pMonomial p (fun i => ((t i : L₁) : Ω)) J ∈ S := S.mul_mem (S.pow_mem (hA0S _ hjA) _) (hA0S _ (hTA J))
    obtain ⟨b, -, huniq⟩ := htb _ hf
    have e1 : j ^ p * pMonomial p (fun i => ((t i : L₁) : Ω)) J = ∑ K, pMonomial p (fun i => ((t i : L₁) : Ω)) K * ((Em * Cm) J K) ^ p := by
      rw [hE J, Finset.sum_congr rfl (fun I _ => by rw [hC I])]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro K _
      rw [Matrix.mul_apply, sum_pow_char, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      simp only [Em, Cm, Matrix.of_apply]
      ring
    have e2 : j ^ p * pMonomial p (fun i => ((t i : L₁) : Ω)) J = ∑ K, pMonomial p (fun i => ((t i : L₁) : Ω)) K * (Matrix.diagonal (fun _ => j) J K) ^ p := by
      rw [Finset.sum_eq_single J]
      · simp only [Matrix.diagonal_apply_eq]; ring
      · intro K _ hK
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hK), zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
      · intro hJ; exact absurd (Finset.mem_univ J) hJ
    have m1 : ∀ K, (Em * Cm) J K ∈ S := fun K => by
      rw [Matrix.mul_apply]
      exact S.sum_mem (fun I _ => S.mul_mem (hA0S _ (hEA J I)) (hCS I K))
    have m2 : ∀ K, Matrix.diagonal (fun _ => j) J K ∈ S := fun K => by
      by_cases h : J = K
      · subst h; rw [Matrix.diagonal_apply_eq]; exact hA0S _ hjA
      · rw [Matrix.diagonal_apply_ne _ h]; exact S.zero_mem
    exact congrFun ((huniq _ ⟨m1, e1⟩).trans (huniq _ ⟨m2, e2⟩).symm) K
  set N := Fintype.card (Fin n → Fin p)
  have hdet : Em.det * Cm.det = j ^ N := by
    rw [← Matrix.det_mul, key, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  have hC0 : Cm.det ≠ 0 := fun h => by
    rw [h, mul_zero] at hdet; exact pow_ne_zero _ hj0 hdet.symm
  have hE0 : Em.det ≠ 0 := fun h => by
    rw [h, zero_mul] at hdet; exact pow_ne_zero _ hj0 hdet.symm
  have hEdet : Em.det = j ^ N * Cm.det⁻¹ := by rw [← hdet, mul_inv_cancel_right₀ hC0]
  let Em' : Matrix (Fin n → Fin p) (Fin n → Fin p) A₀ := Matrix.of fun J I => ⟨E J I, hEA J I⟩
  have hEm : Em = (A₀.val.toRingHom).mapMatrix Em' := by ext J I; rfl
  have hEdetA : Em.det ∈ A₀ := by
    rw [hEm, ← RingHom.map_det]; exact (Em'.det).2
  have hadjA : ∀ I K, Em.adjugate I K ∈ A₀ := by
    intro I K; rw [hEm, ← RingHom.map_adjugate]; exact (Em'.adjugate I K).2
  have hadj : Em.det • Cm = j • Em.adjugate := by
    have h1 : Em.adjugate * (Em * Cm) = Em.adjugate * Matrix.diagonal (fun _ => j) := by rw [key]
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h1
    rw [h1]
    ext I K
    simp [Matrix.mul_diagonal, mul_comm]
  refine ⟨j * Em.det, A₀.mul_mem hjA hEdetA, mul_ne_zero hj0 hE0, ?_, ?_⟩
  · rw [hEdet]
    exact isUnitMulLaurentMonomial_mul S x hx0 hjmono (isUnitMulLaurentMonomial_mul S x hx0 (isUnitMulLaurentMonomial_pow S x hx0 hjmono N) (isUnitMulLaurentMonomial_inv S x hδ))
  · intro a ha
    obtain ⟨c, hcA, hc⟩ := hjτ a ha
    refine ⟨fun K => ∑ I, j * Em.adjugate I K * c I, fun K => A₀.sum_mem (fun I _ =>
      A₀.mul_mem (A₀.mul_mem hjA (hadjA I K)) (hcA I)), ?_⟩
    have hentry : ∀ I K, Em.det * C I K = j * Em.adjugate I K := by
      intro I K
      have := congrFun (congrFun hadj I) K
      simpa [Cm] using this
    calc (j * Em.det) ^ p * a = Em.det ^ p * (j ^ p * a) := by ring
      _ = ∑ I, Em.det ^ p * (pMonomial p (fun i => ((τ i : L₁) : Ω)) I * c I ^ p) := by rw [hc, Finset.mul_sum]
      _ = ∑ I, ∑ K, pMonomial p (fun i => ((t i : L₁) : Ω)) K * (Em.det * C I K * c I) ^ p := by
        apply Finset.sum_congr rfl
        intro I _
        rw [hC I, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro K _
        ring
      _ = ∑ K, pMonomial p (fun i => ((t i : L₁) : Ω)) K * (∑ I, j * Em.adjugate I K * c I) ^ p := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro K _
        rw [sum_pow_char, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro I _
        rw [hentry]

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
