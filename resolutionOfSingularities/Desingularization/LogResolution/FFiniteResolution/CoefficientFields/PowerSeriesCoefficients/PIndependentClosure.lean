import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ApproximatingSubalgebra
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDifferentialDeterminant
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.ValuationClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PBasisCombinations
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PIndependenceInClosure

section

section
variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] [IsLocalRing R]

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis in
theorem isPBasisPowUnique_add_sq_mul_of_mem_maximalIdeal {n : ℕ} (t t0 : Fin n → R) (hB : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) (μ : R)
    (hμ : μ ∈ maximalIdeal R) (h : Fin n → R) (ht0 : ∀ i, t0 i = t i + μ ^ 2 * h i) : Desingularization.LogResolution.PBasisDerivation.IsPBasisPowUnique p t0 := by
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  let d : Fin n → Derivation (ZMod p) R R := fun j => derivationZModOfInt (dualDerivation hB j)
  have hdt : ∀ i j, d j (t i) = if i = j then 1 else 0 := fun i j => by
    simp only [d, derivationZModOfInt_apply, dualDerivation_apply_basis]
  have hB' : Desingularization.LogResolution.PBasisDerivation.IsPBasisPowUnique p (fun i => t ((Equiv.refl (Fin n)).symm i)) := isPBasisPowUnique_of_isPBasis _ t hB
  apply Desingularization.LogResolution.PBasisDerivation.isPBasisPowUnique_of_isUnit_det hB' d hdt
  have hent : ∀ i j, d j (t0 i) = (if i = j then 1 else 0) + μ * (2 * h i * d j μ + μ * d j (h i)) := by
    intro i j
    rw [ht0 i, map_add, hdt, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul]
    ring
  have hmap : (residue R).mapMatrix (Matrix.of fun i j => d j (t0 i)) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hent, map_add, map_mul,
      (residue_eq_zero_iff μ).2 hμ, zero_mul, add_zero, Matrix.one_apply]
    split_ifs <;> simp
  have hdet : residue R (Matrix.of fun i j => d j (t0 i)).det = 1 := by
    rw [RingHom.map_det, hmap, Matrix.det_one]
  by_contra hn
  have : (Matrix.of fun i j => d j (t0 i)).det ∈ maximalIdeal R := (mem_maximalIdeal _).2 hn
  rw [← residue_eq_zero_iff] at this
  rw [this] at hdet
  exact zero_ne_one hdet

end

section
variable {Ω : Type u} [Field Ω]

theorem card_le_of_linearIndependent_of_mem_span (K1 : Subfield Ω) {ι ι' : Type} [Fintype ι] [Fintype ι'] (u : ι → Ω) (v : ι' → Ω)
    (hu : LinearIndependent K1 u) (huv : ∀ i, u i ∈ Submodule.span K1 (Set.range v)) :
    Fintype.card ι ≤ Fintype.card ι' := by
  set V := Submodule.span K1 (Set.range v)
  let u' : ι → V := fun i => ⟨u i, huv i⟩
  have hu' : LinearIndependent K1 u' := LinearIndependent.of_comp V.subtype hu
  have : FiniteDimensional K1 V := FiniteDimensional.span_of_finite K1 (Set.finite_range v)
  calc Fintype.card ι ≤ Module.finrank K1 V := hu'.fintype_card_le_finrank
    _ ≤ Fintype.card ι' := finrank_range_le_card v

theorem span_le_span_and_linearIndependent_of_card_le (K1 : Subfield Ω) {ι ι' : Type} [Fintype ι] [Fintype ι'] (u : ι → Ω) (v : ι' → Ω)
    (hu : LinearIndependent K1 u) (huv : ∀ i, u i ∈ Submodule.span K1 (Set.range v))
    (hc : Fintype.card ι' ≤ Fintype.card ι) :
    Submodule.span K1 (Set.range v) ≤ Submodule.span K1 (Set.range u) ∧ LinearIndependent K1 v := by
  have hle : Submodule.span K1 (Set.range u) ≤ Submodule.span K1 (Set.range v) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 huv)
  have : FiniteDimensional K1 (Submodule.span K1 (Set.range v)) :=
    FiniteDimensional.span_of_finite K1 (Set.finite_range v)
  have h1 : Module.finrank K1 (Submodule.span K1 (Set.range u)) = Fintype.card ι := finrank_span_eq_card hu
  have h2 : Module.finrank K1 (Submodule.span K1 (Set.range v)) ≤ Fintype.card ι' := finrank_range_le_card v
  have heq : Submodule.span K1 (Set.range u) = Submodule.span K1 (Set.range v) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨heq.ge, ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span]
  have h3 := Submodule.finrank_mono hle
  change Fintype.card ι' = Module.finrank K1 (Submodule.span K1 (Set.range v))
  omega

end

end

section

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem closureSubfield_le_valuationClosure {κ : Subfield Ω} (K : IntermediateField κ Ω) :
    closureSubfield w (K : Set Ω) ≤ CoefficientFields.valuationClosure w K.toSubfield := by
  unfold closureSubfield
  rw [Subfield.closure_le]
  intro x hx ε hε
  exact hx ε hε

theorem eq_zero_of_sum_monomial_mul_pow_eq_zero {κ : Subfield Ω} (K : IntermediateField κ Ω) {N : ℕ} (τ : Fin N → K) (hpb : ThickLocalUniformization.IsPBasis p τ)
    (a : (Fin N → Fin p) → K) (h : ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p = 0) : ∀ I, a I = 0 := by
  obtain ⟨c, -, hc⟩ := hpb 0
  have h1 := hc a h.symm
  have h2 := hc 0 (by simp [zero_pow hp.out.ne_zero])
  intro I
  rw [h1, ← h2]
  rfl

theorem pIndependentWithin_closureSubfield_of_isThick {κ : Subfield Ω} (K : IntermediateField κ Ω) (hth : ThickLocalUniformization.IsThick p (Desingularization.restrict w K))
    {N : ℕ} (τ : Fin N → K) (hpb : ThickLocalUniformization.IsPBasis p τ) :
    PIndependentWithin p (closureSubfield w (K : Set Ω) : Set Ω) (fun i => (τ i : Ω)) := by
  intro a ha hsum I₀
  by_contra hne
  set e := Fintype.equivFin (Fin N → Fin p) with he
  let b : Fin (Fintype.card (Fin N → Fin p)) → K := fun k => ∏ i, τ i ^ (e.symm k i : ℕ)
  have hbe : ∀ I, b (e I) = ∏ i, τ i ^ (I i : ℕ) := fun I => by simp [b]
  have hb : ThickLocalUniformization.IsPIndependent p b := by
    intro α hα k
    have key : ∑ I, (∏ i, τ i ^ (I i : ℕ)) * α (e I) ^ p = 0 := by
      rw [← hα, ← Equiv.sum_comp e]
      simp only [hbe]
    have := eq_zero_of_sum_monomial_mul_pow_eq_zero K τ hpb (fun I => α (e I)) key (e.symm k)
    simpa using this
  obtain ⟨c, hc, hcb⟩ := hth _ b hb
  set η := w (a I₀) with hη
  have hη0 : 0 < η := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hne)
  set B : ℝ≥0 := max 1 (Finset.univ.sup fun I : Fin N → Fin p => w (∏ i, (τ i : Ω) ^ (I i : ℕ))) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB1
  have hBI : ∀ I : Fin N → Fin p, w (∏ i, (τ i : Ω) ^ (I i : ℕ)) ≤ B := fun I =>
    (Finset.le_sup (f := fun I : Fin N → Fin p => w (∏ i, (τ i : Ω) ^ (I i : ℕ))) (Finset.mem_univ I)).trans
      (le_max_right _ _)
  have hcη : 0 < c * η ^ p := mul_pos hc (pow_pos hη0 _)
  set δ : ℝ≥0 := min (min η 1) (c * η ^ p / B) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hη0 one_pos) (div_pos hcη hB0)
  have hδη : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : B * δ ^ p ≤ c * η ^ p := by
    calc B * δ ^ p ≤ B * δ := by gcongr; exact pow_le_of_le_one zero_le hδ1 hp.out.ne_zero
      _ ≤ B * (c * η ^ p / B) := by gcongr; exact min_le_right _ _
      _ = c * η ^ p := mul_div_cancel₀ _ hB0.ne'
  have hap : ∀ I, ∃ y ∈ K.toSubfield, w (a I - y) < δ := fun I => (closureSubfield_le_valuationClosure w K (ha I)) δ hδ0
  choose α hαK hα using hap
  let α' : (Fin N → Fin p) → K := fun I => ⟨α I, hαK I⟩
  have h1 := hcb (fun k => α' (e.symm k)) (e I₀)
  have hL : Desingularization.restrict w K (α' (e.symm (e I₀))) = w (α I₀) := by simp [α']; rfl
  have hR : Desingularization.restrict w K (∑ j, b j * α' (e.symm j) ^ p) = w (∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * α I ^ p) := by
    change w ((∑ j, b j * α' (e.symm j) ^ p : K) : Ω) = _
    rw [← Equiv.sum_comp e]
    simp only [hbe, Equiv.symm_apply_apply]
    push_cast
    rfl
  rw [hL, hR] at h1
  have hdiff : ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * α I ^ p =
      ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * (α I - a I) ^ p := by
    have : ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * (α I - a I) ^ p =
        ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * α I ^ p - ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * a I ^ p := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [sub_pow_char, mul_sub]
    rw [this, hsum, sub_zero]
  have hlt : w (∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * (α I - a I) ^ p) < c * η ^ p := by
    refine Valuation.map_sum_lt w hcη.ne' fun I _ => ?_
    rw [map_mul, map_pow]
    have hx : w (α I - a I) < δ := by rw [Valuation.map_sub_swap]; exact hα I
    calc w (∏ i, (τ i : Ω) ^ (I i : ℕ)) * w (α I - a I) ^ p ≤ B * w (α I - a I) ^ p := by
          gcongr; exact hBI I
      _ < B * δ ^ p := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hx zero_le hp.out.ne_zero) hB0
      _ ≤ c * η ^ p := hδc
  have hαη : w (α I₀) = η := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [Valuation.map_sub_swap]
    exact lt_of_lt_of_le (hα I₀) hδη
  rw [hαη, hdiff] at h1
  exact absurd (lt_of_le_of_lt h1 hlt) (lt_irrefl _)

end

section

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

section
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

noncomputable def frobeniusImage (F : Subfield Ω) : Subfield Ω := F.map (frobenius Ω p)

theorem mem_frobeniusImage {F : Subfield Ω} {c : Ω} : c ∈ frobeniusImage (p := p) F ↔ ∃ a ∈ F, a ^ p = c := by
  simp [frobeniusImage, Subfield.mem_map, frobenius_def]

theorem subfield_smul_eq_mul (K1 : Subfield Ω) (c : K1) (x : Ω) : c • x = (c : Ω) * x := rfl

theorem linearIndependent_monomials_of_pIndependentWithin (F : Subfield Ω) {n : ℕ} (t : Fin n → Ω) (h : PIndependentWithin p (F : Set Ω) t) :
    LinearIndependent (frobeniusImage (p := p) F) (fun I : Fin n → Fin p => ∏ i, t i ^ (I i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg I
  choose a ha hap using fun J => (mem_frobeniusImage (p := p)).1 (g J).2
  have h0 := h a ha (by
    rw [← hg]; refine Finset.sum_congr rfl fun J _ => ?_
    rw [subfield_smul_eq_mul, hap J, mul_comm])
  apply Subtype.ext
  rw [← hap I, h0 I]; simp [hp.out.ne_zero]

theorem pIndependentWithin_of_linearIndependent (F : Subfield Ω) {n : ℕ} (t : Fin n → Ω)
    (h : LinearIndependent (frobeniusImage (p := p) F) (fun I : Fin n → Fin p => ∏ i, t i ^ (I i : ℕ))) :
    PIndependentWithin p (F : Set Ω) t := by
  rw [Fintype.linearIndependent_iff] at h
  intro a ha hs I
  have h0 := h (fun J => ⟨a J ^ p, (mem_frobeniusImage (p := p)).2 ⟨a J, ha J, rfl⟩⟩) (by
    rw [← hs]; refine Finset.sum_congr rfl fun J _ => ?_
    rw [subfield_smul_eq_mul, mul_comm]) I
  have : a I ^ p = 0 := congrArg Subtype.val h0
  exact pow_eq_zero_iff (hp.out.ne_zero) |>.1 this

theorem sum_monomial_mul_pow_mem_span (F : Subfield Ω) {n : ℕ} (t : Fin n → Ω) (a : (Fin n → Fin p) → Ω) (ha : ∀ I, a I ∈ F) :
    ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p ∈
      Submodule.span (frobeniusImage (p := p) F) (Set.range (fun I : Fin n → Fin p => ∏ i, t i ^ (I i : ℕ))) := by
  refine Submodule.sum_mem _ fun I _ => ?_
  have : (∏ i, t i ^ (I i : ℕ)) * a I ^ p =
      (⟨a I ^ p, (mem_frobeniusImage (p := p)).2 ⟨a I, ha I, rfl⟩⟩ : frobeniusImage (p := p) F) • (∏ i, t i ^ (I i : ℕ)) := by
    rw [subfield_smul_eq_mul, mul_comm]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

theorem exists_eq_sum_monomial_mul_pow_of_mem_span (F : Subfield Ω) {n : ℕ} (t : Fin n → Ω) {f : Ω}
    (hf : f ∈ Submodule.span (frobeniusImage (p := p) F) (Set.range (fun I : Fin n → Fin p => ∏ i, t i ^ (I i : ℕ)))) :
    ∃ a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ F) ∧ f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
  choose a ha hap using fun J => (mem_frobeniusImage (p := p)).1 (c J).2
  refine ⟨a, ha, ?_⟩
  rw [← hc]; refine Finset.sum_congr rfl fun J _ => ?_
  rw [subfield_smul_eq_mul, hap J, mul_comm]

theorem pIndependentWithin_mono {S T : Set Ω} (hTS : T ⊆ S) {n : ℕ} {t : Fin n → Ω} (h : PIndependentWithin p S t) : PIndependentWithin p T t :=
  fun a ha hs => h a (fun I => hTS (ha I)) hs

theorem card_fin_fun_fin_eq_pow (n : ℕ) : Fintype.card (Fin n → Fin p) = p ^ n := by simp

end

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem subset_closureSubfield (K : Set Ω) : K ⊆ (closureSubfield w K : Set Ω) := fun x hx =>
  Subfield.subset_closure (fun ε hε => ⟨x, hx, by simpa using hε⟩)

theorem coe_append_append {A : Type*} [SetLike A Ω] {S : A} {a b c : ℕ} (x : Fin a → S) (y : Fin b → S) (z : Fin c → S) :
    (fun i => ((Fin.append (Fin.append x y) z i : S) : Ω)) =
      Fin.append (Fin.append (fun i => (x i : Ω)) (fun i => (y i : Ω))) (fun i => (z i : Ω)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.append_left, Fin.append_right]
  · simp [Fin.append_right]

end

section

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem approximantsArePBasis : ApproximantsArePBasis p Ω w := by
  intro κ K hFF hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hF t0 ht0S ht0c
  obtain ⟨hreg, -, hmax, -, -, -, hSsp, hCompletionSubClosure⟩ := hF
  set F : Subfield Ω := closureSubfield w (K : Set Ω) with hFdef
  have hKF : (K : Set Ω) ⊆ (F : Set Ω) := subset_closureSubfield (w := w) _
  set S := completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) with hSdef
  have happ := coe_append_append (S := d.R) d.x d.y d.W
  set tt : Fin (d.r + d.c + d.s) → Ω := fun i => ((Fin.append (Fin.append d.x d.y) d.W i : d.R) : Ω) with htt
  have hspF : PBasisAndFrobeniusFiniteness.PSpansWithin p (F : Set Ω) tt := by rw [happ]; exact hsp.1
  have hinF : PIndependentWithin p (F : Set Ω) tt := by rw [happ]; exact hsp.2
  have hspS : PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) tt := by rw [happ]; exact hSsp
  let tS : Fin (d.r + d.c + d.s) → S := fun i => ⟨tt i, mem_adicCompletion_of_mem w _ (Fin.append (Fin.append d.x d.y) d.W i).2⟩
  have hB : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p tS := by
    intro f
    obtain ⟨a, ha, hfa⟩ := hspS f.1 f.2
    refine ⟨fun I => ⟨a I, ha I⟩, ?_, ?_⟩
    · apply Subtype.ext
      simp only [PBasisAndFrobeniusFiniteness.pMonomial] at hfa
      rw [hfa]; simp [PBasisAndFrobeniusFiniteness.pMonomial, tS]
    · intro b hb
      funext I
      apply Subtype.ext
      have hb' : (f : Ω) = ∑ J, (∏ i, tt i ^ (J i : ℕ)) * (b J : Ω) ^ p := by
        rw [hb]; simp [PBasisAndFrobeniusFiniteness.pMonomial, tS]
      have hz := hinF (fun J => (b J : Ω) - a J) (fun J => F.sub_mem (hCompletionSubClosure (b J).2) (hCompletionSubClosure (ha J))) (by
        simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
        simp only [PBasisAndFrobeniusFiniteness.pMonomial] at hfa
        rw [← hb', ← hfa, sub_self]) I
      exact sub_eq_zero.1 hz
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have hμ0 : (∏ i, ((d.x i : d.R) : Ω)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
  haveI := hreg
  let μS : S := ⟨∏ i, ((d.x i : d.R) : Ω), show _ ∈ adicCompletion w d.R.toSubring from
    mem_adicCompletion_of_mem w _ (d.R.toSubring.prod_mem fun i _ => (d.x i).2)⟩
  have hμm : μS ∈ maximalIdeal S := (hmax μS).2 (regularLocalChartData_valuation_prod_lt_one d)
  let hS : Fin (d.r + d.c + d.s) → S := fun i => ⟨_, ht0c i⟩
  let t0S : Fin (d.r + d.c + d.s) → S := fun i => ⟨t0 i, ht0S i⟩
  have ht0 : ∀ i, t0S i = tS i + μS ^ 2 * hS i := fun i => by
    apply Subtype.ext
    change (t0 i : Ω) = tt i + (∏ i, ((d.x i : d.R) : Ω)) ^ 2 * (((t0 i : Ω) - tt i) / (∏ i, ((d.x i : d.R) : Ω)) ^ 2)
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hμ0)]; ring
  have hJ := isPBasisPowUnique_add_sq_mul_of_mem_maximalIdeal tS t0S hB μS hμm hS ht0
  have ha : PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (fun i => (t0 i : Ω)) := by
    intro f hf
    obtain ⟨a, hfa⟩ := hJ.1 ⟨f, hf⟩
    refine ⟨fun I => a I, fun I => (a I).2, ?_⟩
    have := congrArg Subtype.val hfa
    simpa [PBasisAndFrobeniusFiniteness.pMonomial, t0S] using this
  have hb : PIndependentWithin p (F : Set Ω) (fun i => (t0 i : Ω)) := by
    refine pIndependentWithin_of_linearIndependent F _ (span_le_span_and_linearIndependent_of_card_le _ _ _ (linearIndependent_monomials_of_pIndependentWithin F tt hinF) (fun J => ?_) le_rfl).2
    have hmem : (∏ i, tt i ^ (J i : ℕ)) ∈ adicCompletion w d.R.toSubring :=
      mem_adicCompletion_of_mem w _ (d.R.toSubring.prod_mem fun i _ => d.R.toSubring.pow_mem
        (Fin.append (Fin.append d.x d.y) d.W i).2 _)
    obtain ⟨a, haS, hfa⟩ := ha _ hmem
    rw [hfa]; exact sum_monomial_mul_pow_mem_span F _ a fun I => hCompletionSubClosure (haS I)
  refine ⟨ha, hb, ?_⟩
  have hτF := pIndependentWithin_closureSubfield_of_isThick w K hth τ hpb
  have hc1 := card_le_of_linearIndependent_of_mem_span _ _ _ (linearIndependent_monomials_of_pIndependentWithin F _ hτF) (fun J => by
    have hmem : (∏ i, (τ i : Ω) ^ (J i : ℕ)) ∈ (F : Set Ω) := hKF (by
      have : ((∏ i, τ i ^ (J i : ℕ) : K) : Ω) = ∏ i, (τ i : Ω) ^ (J i : ℕ) := by simp
      rw [← this]; exact (∏ i, τ i ^ (J i : ℕ) : K).2)
    obtain ⟨a, haF, hfa⟩ := hspF _ hmem
    rw [hfa]; exact sum_monomial_mul_pow_mem_span F tt a haF)
  rw [card_fin_fun_fin_eq_pow, card_fin_fun_fin_eq_pow] at hc1
  have hNn : N ≤ d.r + d.c + d.s := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 hc1
  have hKsp : ∀ f ∈ (K : Set Ω), f ∈ Submodule.span (frobeniusImage (p := p) K.toSubfield)
      (Set.range (fun I : Fin N → Fin p => ∏ i, (τ i : Ω) ^ (I i : ℕ))) := by
    intro f hf
    obtain ⟨a, hfa, -⟩ := hpb ⟨f, hf⟩
    have : f = ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * (a I : Ω) ^ p := by
      have := congrArg Subtype.val hfa; simpa using this
    rw [this]; exact sum_monomial_mul_pow_mem_span K.toSubfield _ _ fun I => (a I).2
  have hc2 := span_le_span_and_linearIndependent_of_card_le (frobeniusImage (p := p) K.toSubfield) _ _
    (linearIndependent_monomials_of_pIndependentWithin K.toSubfield _ (pIndependentWithin_mono hKF hb)) (fun J => hKsp _ (by
      have : ((∏ i, t0 i ^ (J i : ℕ) : K) : Ω) = ∏ i, (t0 i : Ω) ^ (J i : ℕ) := by simp
      rw [← this]; exact (∏ i, t0 i ^ (J i : ℕ) : K).2))
    (by rw [card_fin_fun_fin_eq_pow, card_fin_fun_fin_eq_pow]; exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hNn)
  intro f hf
  exact exists_eq_sum_monomial_mul_pow_of_mem_span K.toSubfield _ (hc2.1 (hKsp f hf))

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PIndependenceInClosure
