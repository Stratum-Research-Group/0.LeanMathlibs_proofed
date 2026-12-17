import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}


open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

def congModIdeal (R R' : Subalgebra k Ω) {ι : Type} [Fintype ι] (z : ι → Ω) (hR : R ≤ R') : Subalgebra k Ω where
  carrier := {g | g ∈ R' ∧ ∃ g₀ ∈ R, MemIdealSpan R' z (g - g₀)}
  mul_mem' := by
    rintro a b ⟨ha, a₀, ha₀, hA⟩ ⟨hb, b₀, hb₀, hB⟩
    refine ⟨mul_mem ha hb, a₀ * b₀, mul_mem ha₀ hb₀, ?_⟩
    have : a * b - a₀ * b₀ = a * (b - b₀) + b₀ * (a - a₀) := by ring
    rw [this]; exact (hB.mul_left ha).add (hA.mul_left (hR hb₀))
  add_mem' := by
    rintro a b ⟨ha, a₀, ha₀, hA⟩ ⟨hb, b₀, hb₀, hB⟩
    refine ⟨add_mem ha hb, a₀ + b₀, add_mem ha₀ hb₀, ?_⟩
    have : a + b - (a₀ + b₀) = (a - a₀) + (b - b₀) := by ring
    rw [this]; exact hA.add hB
  algebraMap_mem' c := ⟨R'.algebraMap_mem c, algebraMap k Ω c, R.algebraMap_mem c, by
    rw [sub_self]; exact MemIdealSpan.zero⟩

def polyEvalSubalgebra {l : IntermediateField k Ω} (R : Subalgebra k Ω) {N : ℕ} (z : Fin N → Ω) : Subalgebra k Ω where
  carrier := {g | ∃ P : MvPolynomial (Fin N) l, (∀ d, ((P.coeff d : l) : Ω) ∈ R) ∧ g = MvPolynomial.aeval z P}
  mul_mem' := by
    classical
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    refine ⟨P * Q, fun d => ?_, (map_mul _ _ _).symm⟩
    rw [MvPolynomial.coeff_mul]
    push_cast
    exact sum_mem fun x _ => mul_mem (hP _) (hQ _)
  add_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add_apply]; exact add_mem (hP d) (hQ d), (map_add _ _ _).symm⟩
  algebraMap_mem' c := by
    classical
    refine ⟨MvPolynomial.C (algebraMap k l c), fun d => ?_, by rw [MvPolynomial.aeval_C]; rfl⟩
    rw [MvPolynomial.coeff_C]
    split_ifs
    exacts [R.algebraMap_mem c, zero_mem _]

variable [hq : Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

def SpannedModMaximal (w : Valuation Ω ℝ≥0) (R : Subalgebra k Ω) {n : ℕ} (W : Fin n → Ω) (f : Ω) : Prop :=
  ∃ g : (Fin n → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R) ∧
    w (f - ∑ I, pMonomial (ringExpChar Ω) W I * g I ^ (ringExpChar Ω)) < 1

theorem SpannedModMaximal.add {R : Subalgebra k Ω} {n : ℕ} {W : Fin n → Ω} {f f' : Ω} (h : SpannedModMaximal w R W f) (h' : SpannedModMaximal w R W f') :
    SpannedModMaximal w R W (f + f') := by
  obtain ⟨g, hg, h1⟩ := h
  obtain ⟨g', hg', h2⟩ := h'
  refine ⟨g + g', fun I => add_mem (hg I) (hg' I), ?_⟩
  have : f + f' - ∑ I, pMonomial (ringExpChar Ω) W I * (g + g') I ^ (ringExpChar Ω) =
      (f - ∑ I, pMonomial (ringExpChar Ω) W I * g I ^ (ringExpChar Ω)) +
        (f' - ∑ I, pMonomial (ringExpChar Ω) W I * g' I ^ (ringExpChar Ω)) := by
    simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]; ring
  rw [this]; exact Valuation.map_add_lt _ h1 h2

omit [CharP Ω (ringExpChar Ω)] in
theorem SpannedModMaximal.of_valuation_lt_one {R : Subalgebra k Ω} {n : ℕ} {W : Fin n → Ω} {f : Ω} (h : w f < 1) : SpannedModMaximal w R W f :=
  ⟨0, fun _ => zero_mem _, by simpa [hq.out.ne_zero] using h⟩

omit [CharP Ω (ringExpChar Ω)] in
theorem SpannedModMaximal.pMonomial_mul_pow {R : Subalgebra k Ω} {n : ℕ} {W : Fin n → Ω} (I : Fin n → Fin (ringExpChar Ω)) {g : Ω}
    (hg : g ∈ R) : SpannedModMaximal w R W (pMonomial (ringExpChar Ω) W I * g ^ (ringExpChar Ω)) := by
  classical
  refine ⟨Pi.single I g, fun J => ?_, ?_⟩
  · rw [Pi.single_apply]; split_ifs; exacts [hg, zero_mem _]
  · rw [Finset.sum_eq_single I (fun J _ hJ => by simp [Pi.single_apply, hJ, hq.out.ne_zero]) (by simp)]
    simp

omit hq [CharP Ω (ringExpChar Ω)] in
theorem SpannedModMaximal.mul_pow {R : Subalgebra k Ω} (hR : ∀ f ∈ R, w f ≤ 1) {n : ℕ} {W : Fin n → Ω} {f u : Ω} (h : SpannedModMaximal w R W f)
    (hu : u ∈ R) : SpannedModMaximal w R W (f * u ^ (ringExpChar Ω)) := by
  obtain ⟨g, hg, h1⟩ := h
  refine ⟨fun I => g I * u, fun I => mul_mem (hg I) hu, ?_⟩
  have : f * u ^ (ringExpChar Ω) - ∑ I, pMonomial (ringExpChar Ω) W I * (g I * u) ^ (ringExpChar Ω) =
      (f - ∑ I, pMonomial (ringExpChar Ω) W I * g I ^ (ringExpChar Ω)) * u ^ (ringExpChar Ω) := by
    simp only [_root_.mul_pow, sub_mul, Finset.sum_mul, mul_assoc]
  rw [this, map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one' (hR u hu) _)) h1

theorem SpannedModMaximal.sum {R : Subalgebra k Ω} {n : ℕ} {W : Fin n → Ω} {α : Type*} (s : Finset α) {F : α → Ω}
    (h : ∀ a ∈ s, SpannedModMaximal w R W (F a)) : SpannedModMaximal w R W (∑ a ∈ s, F a) :=
  Finset.sum_induction F (SpannedModMaximal w R W) (fun _ _ => SpannedModMaximal.add) (SpannedModMaximal.of_valuation_lt_one (by simp)) h

theorem exists_chart_extension_of_isGaussTuple (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {l K' : IntermediateField k Ω} (C : ValuationChart w l)
    {N : ℕ} (z : Fin N → Ω) (hG : IsGaussTuple w l z) (hz1 : ∀ i, w (z i) = 1) (s : Finset Ω) {r' c' : ℕ} (x' : Fin r' → Ω)
    (y' : Fin c' → Ω) (R' : Subalgebra k Ω) (hK' : K' = l ⊔ IntermediateField.adjoin k (Set.range z ∪ (s : Set Ω)))
    (hR' : R' = centerSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range z ∪ (s : Set Ω)))) (hs : ∀ a ∈ s, w a ≤ 1)
    (hx : ∀ i, x' i ∈ R' ∧ w (x' i) < 1) (hy : ∀ j, y' j ∈ R' ∧ w (y' j) < 1)
    (hsI : ∀ a ∈ s, MemIdealSpan R' (Sum.elim x' y') a) (hxy : ∀ i, MemIdealSpan R' (Sum.elim x' y') (C.params i))
    (hvi : Desingularization.MultiplicativelyIndependentValues w x') (hr : r' = Desingularization.rationalRank (Desingularization.restrict w K')) (hint : ResidueIntegral w K' R')
    (hpb : IsPBasisIn (ringExpChar Ω) K' (Sum.elim x' (Sum.elim y' (Fin.append C.W z)))) :
    ∃ C' : ValuationChart w K', C'.R = R' ∧ C'.HasParams x' y' ∧ C'.HasResidueCoords (Fin.append C.W z) ∧ ∀ κ, C.IsCenterOfFiniteType κ → C'.IsCenterOfFiniteType κ := by
  classical
  set u : Fin r' ⊕ Fin c' → Ω := Sum.elim x' y' with hu
  set T : Set Ω := Set.range z ∪ (s : Set Ω) with hT
  set B := C.R ⊔ Algebra.adjoin k T with hB
  have hT1 : ∀ a ∈ T, w a ≤ 1 := by rintro a (⟨i, rfl⟩ | ha); exacts [(hz1 i).le, hs a ha]
  have hle1 : ∀ f ∈ R', w f ≤ 1 := by
    rw [hR']; exact centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C.valuation_le_one hf) hT1)
  have hBR : B ≤ R' := by rw [hR']; exact le_centerSubalgebra _
  have hCR : C.R ≤ R' := le_sup_left.trans hBR
  have hTR : ∀ a ∈ T, a ∈ R' := fun a ha =>
    hBR ((le_sup_right : Algebra.adjoin k T ≤ _) (Algebra.subset_adjoin ha))
  have hzR : ∀ i, z i ∈ R' := fun i => hTR _ (Or.inl ⟨i, rfl⟩)
  have hI : ∀ f, MemIdealSpan R' u f → w f < 1 := fun f hf =>
    MemIdealSpan.valuation_lt_one hle1 (by rintro (i | j); exacts [(hx i).2, (hy j).2]) hf
  have hmonR : ∀ d : Fin N →₀ ℕ, laurentMonomial z (fun i => (d i : ℤ)) ∈ R' := fun d => Desingularization.LogResolution.LocalMonomialization.laurentMonomial_mem hzR fun i => by simp
  have hPR : polyEvalSubalgebra (l := l) C.R z ≤ R' := by
    rintro _ ⟨P, hP, rfl⟩
    rw [aeval_eq_sum_monomialTerm]; exact sum_mem fun d _ => mul_mem (hCR (hP d)) (hmonR d)
  have hcong : ∀ g ∈ B, ∃ P : MvPolynomial (Fin N) l, (∀ d, ((P.coeff d : l) : Ω) ∈ C.R) ∧
      MemIdealSpan R' u (g - MvPolynomial.aeval z P) := by
    intro g hg
    have : B ≤ congModIdeal (polyEvalSubalgebra (l := l) C.R z) R' u hPR := by
      refine sup_le (fun g hg => ⟨hCR hg, g, ⟨MvPolynomial.C ⟨g, C.mem_of_mem_centerRing hg⟩, fun d => ?_, ?_⟩,
        by rw [sub_self]; exact MemIdealSpan.zero⟩) (Algebra.adjoin_le ?_)
      · rw [MvPolynomial.coeff_C]; split_ifs; exacts [hg, zero_mem _]
      · rw [MvPolynomial.aeval_C]; rfl
      · rintro a (⟨i, rfl⟩ | ha)
        · refine ⟨hzR i, z i, ⟨MvPolynomial.X i, fun d => ?_, by simp⟩, by rw [sub_self]; exact MemIdealSpan.zero⟩
          rw [MvPolynomial.coeff_X']; split_ifs; exacts [one_mem _, zero_mem _]
        · exact ⟨hTR a (Or.inr ha), 0, zero_mem _, by rw [sub_zero]; exact hsI a ha⟩
    obtain ⟨-, _, ⟨P, hP, rfl⟩, h⟩ := this hg
    exact ⟨P, hP, h⟩
  have hco : ∀ (P : MvPolynomial (Fin N) l) d, w (P.coeff d : l) ≤ w (MvPolynomial.aeval z P) := fun P d => by
    simpa [hz1] using hG.2 P d
  have hPs : ∀ P : MvPolynomial (Fin N) l, (∀ d, ((P.coeff d : l) : Ω) ∈ C.R) → (∀ d, w (P.coeff d : l) < 1) →
      MemIdealSpan R' u (MvPolynomial.aeval z P) := fun P hP h1 => by
    rw [aeval_eq_sum_monomialTerm]
    refine MemIdealSpan.sum _ fun d _ => ?_
    rw [monomialTerm, mul_comm]
    exact (MemIdealSpan.trans hCR hxy (C.memIdealSpan_params (hP d) (h1 d))).mul_left (hmonR d)
  have hsmall : ∀ g ∈ B, w g < 1 → MemIdealSpan R' u g := by
    intro g hg h1
    obtain ⟨P, hP, hd⟩ := hcong g hg
    have h0 : w (MvPolynomial.aeval z P) < 1 := by
      rw [show MvPolynomial.aeval z P = g - (g - MvPolynomial.aeval z P) by ring]
      exact Valuation.map_sub_lt _ h1 (hI _ hd)
    rw [show g = (g - MvPolynomial.aeval z P) + MvPolynomial.aeval z P by ring]
    exact hd.add (hPs P hP fun d => (hco P d).trans_lt h0)
  have hmem : ∀ f ∈ R', ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h := fun f hf => by rw [hR'] at hf; exact hf
  have hinv : ∀ h ∈ B, w h = 1 → h⁻¹ ∈ R' := fun h hh h1 => by rw [hR']; exact inv_mem_centerSubalgebra (le_centerSubalgebra _ hh) h1
  have haff : ∀ κ B₀, IsAffineModel κ w l B₀ → C.R = centerSubalgebra w B₀ →
      ∃ B₁, IsAffineModel κ w K' B₁ ∧ (R' : Set Ω) = centerLocalization w B₁ := by
    intro κ B₀ hB₀ hRB
    have e : T = ((Finset.univ.image z ∪ s : Finset Ω) : Set Ω) := by simp [hT]
    refine ⟨B₀ ⊔ Algebra.adjoin k T, ?_, by rw [hR', hB, hRB, centerSubalgebra_sup_centerSubalgebra]; exact coe_centerSubalgebra _⟩
    rw [hK', e]
    exact hB₀.sup_adjoin hw _ fun a ha => hT1 a (by rw [e]; exact ha)
  have hspan : ∀ g ∈ B, SpannedModMaximal w R' (Fin.append C.W z) g := by
    intro g hg
    obtain ⟨P, hP, hd⟩ := hcong g hg
    rw [show g = (g - MvPolynomial.aeval z P) + MvPolynomial.aeval z P by ring]
    refine (SpannedModMaximal.of_valuation_lt_one (hI _ hd)).add ?_
    rw [aeval_eq_sum_monomialTerm]
    refine SpannedModMaximal.sum _ fun d _ => ?_
    obtain ⟨c, hc, h1⟩ := C.res_pb _ (hP d)
    set m := laurentMonomial z (fun i => (d i : ℤ)) with hm
    rw [show monomialTerm z P d = ((P.coeff d : l) - ∑ I, (∏ j, C.W j ^ (I j : ℕ)) * c I ^ (ringExpChar Ω)) * m +
      ∑ I, (∏ j, C.W j ^ (I j : ℕ)) * c I ^ (ringExpChar Ω) * m by rw [← Finset.sum_mul, monomialTerm]; ring]
    refine (SpannedModMaximal.of_valuation_lt_one ?_).add (SpannedModMaximal.sum _ fun I _ => ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hle1 _ (hmonR d))) h1
    · let J : Fin N → Fin (ringExpChar Ω) := fun i => ⟨d i % (ringExpChar Ω), Nat.mod_lt _ hq.out.pos⟩
      have e : (∏ j, C.W j ^ (I j : ℕ)) * c I ^ (ringExpChar Ω) * m =
          pMonomial (ringExpChar Ω) (Fin.append C.W z) (Fin.append I J) *
            (c I * ∏ i, z i ^ (d i / (ringExpChar Ω))) ^ (ringExpChar Ω) := by
        have e1 : m = (∏ i, z i ^ (d i % (ringExpChar Ω))) *
            (∏ i, z i ^ (d i / (ringExpChar Ω))) ^ (ringExpChar Ω) := by
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [zpow_natCast, ← pow_mul, ← pow_add, Nat.mod_add_div']
        simp only [pMonomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right, J, mul_pow, e1]
        ring
      rw [e]
      exact SpannedModMaximal.pMonomial_mul_pow _ (mul_mem (hCR (hc I)) (prod_mem fun i _ => pow_mem (hzR i) _))
  have hpind : ∀ g : (Fin (C.s + N) → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R') →
      w (∑ I, pMonomial (ringExpChar Ω) (Fin.append C.W z) I * g I ^ (ringExpChar Ω)) < 1 → ∀ I, w (g I) < 1 := by
    intro g hg h1
    choose n hn h hh hh1 e using fun I => hmem _ (hg I)
    set H := ∏ I, h I with hH
    have hH1 : w H = 1 := by rw [hH, map_prod]; exact Finset.prod_eq_one fun I _ => hh1 I
    have hgB : ∀ I, g I * H ∈ B := fun I => by
      have h0 : h I ≠ 0 := fun h0 => by have := hh1 I; rw [h0] at this; simp at this
      rw [hH, ← Finset.mul_prod_erase _ _ (Finset.mem_univ I), e I, ← mul_assoc, div_mul_cancel₀ _ h0]
      exact mul_mem (hn I) (prod_mem fun J _ => hh J)
    choose P hP hd using fun I => hcong _ (hgB I)
    haveI : CharP l (ringExpChar Ω) := (RingHom.charP_iff_charP l.val.toRingHom (ringExpChar Ω)).2 inferInstance
    let b : (Fin C.s → Fin (ringExpChar Ω)) → l := fun I =>
      ⟨pMonomial (ringExpChar Ω) C.W I, C.mem_of_mem_centerRing (prod_mem fun j _ => pow_mem (C.W_mem j) _)⟩
    let Q : MvPolynomial (Fin N) l := ∑ t : (Fin C.s → Fin (ringExpChar Ω)) × (Fin N → Fin (ringExpChar Ω)),
      MvPolynomial.monomial (GaussTupleExponents.exponentFinsupp t.2) (b t.1) * P (Fin.append t.1 t.2) ^ (ringExpChar Ω)
    have hQ : MvPolynomial.aeval z Q = ∑ I, pMonomial (ringExpChar Ω) (Fin.append C.W z) I *
        (MvPolynomial.aeval z (P I)) ^ (ringExpChar Ω) := by
      rw [GaussTupleExponents.sum_pMonomial_append, map_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [map_mul, map_pow, GaussTupleExponents.aeval_monomial_exponentFinsupp]; rfl
    have hW1 : ∀ I, w (pMonomial (ringExpChar Ω) (Fin.append C.W z) I) ≤ 1 := fun I =>
      hle1 _ (prod_mem fun j _ => pow_mem (by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [Fin.append_left]; exact hCR (C.W_mem i)
        · rw [Fin.append_right]; exact hzR i) _)
    have hQ1 : w (MvPolynomial.aeval z Q) < 1 := by
      have e2 : MvPolynomial.aeval z Q =
          (∑ I, pMonomial (ringExpChar Ω) (Fin.append C.W z) I * g I ^ (ringExpChar Ω)) * H ^ (ringExpChar Ω) -
          ∑ I, pMonomial (ringExpChar Ω) (Fin.append C.W z) I *
            (g I * H - MvPolynomial.aeval z (P I)) ^ (ringExpChar Ω) := by
        rw [hQ, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun I _ => by rw [sub_pow_char, mul_pow]; ring
      rw [e2]
      refine Valuation.map_sub_lt _ (by rw [map_mul, map_pow, hH1]; simpa using h1)
        (Valuation.map_sum_lt _ one_ne_zero fun I _ => ?_)
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hW1 I))
        (pow_lt_one₀ zero_le (hI _ (hd I)) hq.out.ne_zero)
    intro I
    obtain ⟨⟨I₁, J⟩, rfl⟩ := (Fin.appendEquiv C.s N).surjective I
    have hc : ∀ d, w ((P (Fin.append I₁ J)).coeff d : l) < 1 := fun d => by
      refine C.res_pind (fun I => ((P (Fin.append I J)).coeff d : l)) (fun I => hP _ d) ?_ I₁
      have := (hco Q (GaussTupleExponents.exponentFinsupp J + (ringExpChar Ω) • d)).trans_lt hQ1
      rw [GaussTupleExponents.coeff_sum_monomial_mul_pow b (fun t => P (Fin.append t.1 t.2)) J d] at this
      simpa [b, pMonomial] using this
    have h2 := hI _ ((hd (Fin.append I₁ J)).add (hPs _ (hP _) hc))
    rw [sub_add_cancel, map_mul, hH1, mul_one] at h2
    exact h2
  obtain ⟨κ₀, B₀, hB₀, hRB⟩ := C.exists_isAffineModel
  refine ⟨⟨r', c', C.s + N, x', y', Fin.append C.W z, R', ⟨κ₀, haff κ₀ B₀ hB₀ hRB⟩, hx, hy, fun j => ?_, ?_,
    hvi, hr, ?_, hpind, hint, hpb⟩, rfl, ⟨rfl, rfl, fun i => rfl, fun j => rfl⟩,
    ⟨rfl, fun l => by rw [Fin.cast_eq_self]⟩, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact hCR (C.W_mem i)
    · rw [Fin.append_right]; exact hzR i
  · intro f hf h1
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hmem f hf
    have hg1 : w g < 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
    rw [div_eq_mul_inv, mul_comm]; exact memIdealSpan_sum_elim.mp ((hsmall g hg hg1).mul_left (hinv h hh hh1))
  · intro f hf
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hmem f hf
    have h0 : h ≠ 0 := by rintro rfl; simp at hh1
    have := (hspan _ (mul_mem hg (pow_mem hh ((ringExpChar Ω) - 1)))).mul_pow hle1 (hinv h hh hh1)
    rwa [show g * h ^ ((ringExpChar Ω) - 1) * h⁻¹ ^ (ringExpChar Ω) = g / h by
      rw [inv_pow, ← Nat.sub_add_cancel hq.out.one_lt.le, pow_succ]; simp; field_simp] at this
  · rintro κ ⟨B₁, hB₁, h⟩
    exact haff κ B₁ hB₁ (SetLike.coe_injective (h.trans (coe_centerSubalgebra (w := w) B₁).symm))

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
