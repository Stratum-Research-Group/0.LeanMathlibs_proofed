import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairAgreement
import Desingularization.LogResolution.SphericallyCompleteFields.EvalNormEstimates
import Desingularization.LogResolution.SphericallyCompleteFields.IntegralSeriesReduction
import Desingularization.LogResolution.AdditivePolynomials.SphericallyCompleteEmbedding
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AdditivePolynomials.IntegralSeriesReduction

namespace TaylorSubstitutionResidue

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sub_eq_left_of_lt {a b : P} (h : ‖b‖ < ‖a‖) : ‖a - b‖ = ‖a‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a) (y := -b) (by rw [norm_neg]; exact h.ne')
  rw [← sub_eq_add_neg, norm_neg, max_eq_left h.le] at this
  exact this

lemma norm_sum_lt_of_forall_norm_lt {ι : Type*} [Fintype ι] (f : ι → P) {c : ℝ} (hc : 0 < c) (h : ∀ i, ‖f i‖ < c) :
    ‖∑ i, f i‖ < c := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using hc
  · obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.univ : Finset ι) f
    exact hi.trans_lt (h i)

lemma norm_sum_le_one_of_forall_norm_le_one {ι : Type*} [Fintype ι] (f : ι → P) (h : ∀ i, ‖f i‖ ≤ 1) : ‖∑ i, f i‖ ≤ 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.univ : Finset ι) f
    exact hi.trans (h i)

lemma exists_sum_mul_eq_of_mem_closure_union_range (K₂ : Subfield P) (π : Multiplicative ℝ →* Pˣ) {y : P}
    (hy : y ∈ Subring.closure ((K₂ : Set P) ∪ Set.range fun a => ((π a : Pˣ) : P))) :
    ∃ (N : ℕ) (a : Fin N → P) (γ : Fin N → ℝ), (∀ i, a i ∈ K₂) ∧
      y = ∑ i, a i * ((π (Multiplicative.ofAdd (γ i)) : Pˣ) : P) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨g, rfl⟩
    · exact ⟨1, fun _ => x, fun _ => 0, fun _ => hx, by simp⟩
    · exact ⟨1, fun _ => 1, fun _ => Multiplicative.toAdd g, fun _ => K₂.one_mem, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
  | one => exact ⟨1, fun _ => 1, fun _ => 0, fun _ => K₂.one_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, c, g, hc, rfl⟩ := hx
    obtain ⟨r', c', g', hc', rfl⟩ := hy
    refine ⟨r + r', Fin.append c c', Fin.append g g', fun i => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact hc i
      · rw [Fin.append_right]; exact hc' i
    · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  | neg x _ hx =>
    obtain ⟨r, c, g, hc, rfl⟩ := hx
    exact ⟨r, fun i => -c i, g, fun i => K₂.neg_mem (hc i), by simp [Finset.sum_neg_distrib]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r, c, g, hc, rfl⟩ := hx
    obtain ⟨r', c', g', hc', rfl⟩ := hy
    refine ⟨r * r', fun i => c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2,
      fun i => g (finProdFinEquiv.symm i).1 + g' (finProdFinEquiv.symm i).2,
      fun i => K₂.mul_mem (hc _) (hc' _), ?_⟩
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun q => by
      simp only [Equiv.symm_apply_apply, ofAdd_add, map_mul, Units.val_mul]; ring

lemma sum_mul_comp_eq_sum_fiberwise {N : ℕ} (a : Fin N → P) (γ : Fin N → ℝ) (S : Finset ℝ) (hS : ∀ i, γ i ∈ S) (q : ℝ → P) :
    ∑ i, a i * q (γ i) = ∑ s ∈ S, (∑ i ∈ Finset.univ.filter (fun i => γ i = s), a i) * q s := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := γ) (t := S) (fun i _ => hS i)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

lemma inv_apply_mem_of_forall_mem {m : ℕ} (S : Subfield P) (M : Matrix (Fin m) (Fin m) P) (hM : ∀ a b, M a b ∈ S) (a b : Fin m) :
    M⁻¹ a b ∈ S := by
  set M' : Matrix (Fin m) (Fin m) S := Matrix.of fun a b => ⟨M a b, hM a b⟩
  have hMM : M = S.subtype.mapMatrix M' := by ext a b; rfl
  have hinv : M⁻¹ = S.subtype.mapMatrix M'⁻¹ := by
    rw [hMM, Matrix.inv_def, Matrix.inv_def, ← RingHom.map_adjugate, ← RingHom.map_det]
    ext a b
    simp [Matrix.smul_apply, Ring.inverse_eq_inv']
  rw [hinv]
  exact (M'⁻¹ a b).2

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind} {v : Valuation K ℝ≥0} {G : Ground p K v} {s e' : ℕ} (Y : GroundDescentLevel p η t j hj κ G s e')

lemma hasSubst_lift : HasSubst Y.T.lift := hasSubst_of_constantCoeff_zero fun a => (Y.T.lift_int a).2

noncomputable def substTaylorHom : Y.T.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P :=
  (MvPowerSeries.substAlgHom (hasSubst_lift Y)).toRingHom.comp Y.T.taylor

lemma substTaylorHom_apply (x : Y.T.KK) : substTaylorHom Y x = subst Y.T.lift (Y.T.taylor x) := by
  simp [substTaylorHom, coe_substAlgHom]

lemma substTaylorHom_map_eq_expansion (h : K) : substTaylorHom Y ⟨η h, Y.T.L_le h⟩ = Y.T.H.ex ⟨h, trivial⟩ := by
  rw [substTaylorHom_apply]; exact Y.T.lift_L h

lemma norm_coeff_substTaylorHom_le (x : Y.T.KK) (I) : ‖coeff I (substTaylorHom Y x)‖ ≤ ‖x‖ := by
  rw [substTaylorHom_apply]
  exact Desingularization.LogResolution.FiberSystems.TranslationComposition.norm_coeff_subst_le (fun a => (Y.T.lift_int a).2)
    (fun a => (Y.T.lift_int a).1) (norm_nonneg _) (Y.T.norm_coeff_taylor_le x) I

lemma constantCoeff_substTaylorHom (x : Y.T.KK) : constantCoeff (substTaylorHom Y x) = x := by
  classical
  rw [substTaylorHom_apply, constantCoeff_subst (hasSubst_lift Y), finsum_eq_single _ 0]
  · simp [Y.T.constantCoeff_taylor x]
  · intro d hd
    have : ∃ s, d s ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finsupp.ext h)
    obtain ⟨s, hs⟩ := this
    simp only [smul_eq_mul]
    convert mul_zero _
    rw [map_finsuppProd]
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hs) (by simp only [map_pow, (Y.T.lift_int s).2, zero_pow hs])

lemma constantCoeff_baseSeries (i : Fin j) : constantCoeff (Y.T.st i) = 0 := by
  rw [Y.T.st_eq, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma substTaylorHom_coeffField (x : Y.T.K') : substTaylorHom Y ⟨x, Y.T.le₂ x.2⟩ = (C (x : P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) := by
  rw [substTaylorHom_apply, Y.tay'_eq, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_baseSeries Y))
    (hasSubst_lift Y)]
  have : (fun i => subst Y.T.lift (Y.T.st i)) = (0 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) := by
    funext i; exact Y.T.lift_st i
  rw [this, subst_zero_eq_C_constantCoeff, Y.tay'_c]
  ext I; simp

open Classical in
noncomputable def substTaylorExtByZero (x : P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P := if h : x ∈ Y.T.KK then substTaylorHom Y ⟨x, h⟩ else 0

lemma substTaylorExtByZero_eq_substTaylorHom (x : Y.T.KK) : substTaylorExtByZero Y x = substTaylorHom Y x := by
  rw [substTaylorExtByZero, dif_pos x.2]

lemma substTaylorExtByZero_add {x y : P} (hx : x ∈ Y.T.KK) (hy : y ∈ Y.T.KK) : substTaylorExtByZero Y (x + y) = substTaylorExtByZero Y x + substTaylorExtByZero Y y := by
  rw [substTaylorExtByZero, dif_pos (Y.T.KK.add_mem hx hy), substTaylorExtByZero, dif_pos hx, substTaylorExtByZero, dif_pos hy, ← map_add]; rfl

lemma substTaylorExtByZero_mul {x y : P} (hx : x ∈ Y.T.KK) (hy : y ∈ Y.T.KK) : substTaylorExtByZero Y (x * y) = substTaylorExtByZero Y x * substTaylorExtByZero Y y := by
  rw [substTaylorExtByZero, dif_pos (Y.T.KK.mul_mem hx hy), substTaylorExtByZero, dif_pos hx, substTaylorExtByZero, dif_pos hy, ← map_mul]; rfl

lemma substTaylorExtByZero_sum {ι : Type*} [Fintype ι] (f : ι → P) (hf : ∀ i, f i ∈ Y.T.KK) :
    substTaylorExtByZero Y (∑ i, f i) = ∑ i, substTaylorExtByZero Y (f i) := by
  set g : ι → Y.T.KK := fun i => ⟨f i, hf i⟩
  have e : (∑ i, f i) = ((∑ i, g i : Y.T.KK) : P) := by simp [g]
  rw [e, substTaylorExtByZero_eq_substTaylorHom, map_sum]
  exact Finset.sum_congr rfl fun i _ => (substTaylorExtByZero_eq_substTaylorHom Y (g i)).symm

lemma substTaylorExtByZero_of_mem_coeffField {x : P} (hx : x ∈ Y.T.K') : substTaylorExtByZero Y x = C x := by
  rw [substTaylorExtByZero, dif_pos (Y.T.le₂ hx)]; exact substTaylorHom_coeffField Y ⟨x, hx⟩

lemma norm_coeff_substTaylorExtByZero_le {x : P} (hx : x ∈ Y.T.KK) (I) : ‖coeff I (substTaylorExtByZero Y x)‖ ≤ ‖x‖ := by
  rw [substTaylorExtByZero, dif_pos hx]; exact norm_coeff_substTaylorHom_le Y _ I

lemma constantCoeff_substTaylorExtByZero {x : P} (hx : x ∈ Y.T.KK) : constantCoeff (substTaylorExtByZero Y x) = x := by
  rw [substTaylorExtByZero, dif_pos hx]; exact constantCoeff_substTaylorHom Y _

lemma substTaylorExtByZero_of_mem_closure {x : P} (hx : x ∈ closure (Y.T.K' : Set P)) (hxK : x ∈ Y.T.KK) : substTaylorExtByZero Y x = C x := by
  classical
  ext I
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_substTaylorExtByZero Y hxK, coeff_zero_C]
  · rw [coeff_C, if_neg hI]
    by_contra hne
    have hpos : 0 < ‖coeff I (substTaylorExtByZero Y x)‖ := norm_pos_iff.2 hne
    obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 hx _ hpos
    have hbK : b ∈ Y.T.KK := Y.T.le₂ hb
    have e : x = (x - b) + b := by ring
    have h1 : coeff I (substTaylorExtByZero Y x) = coeff I (substTaylorExtByZero Y (x - b)) := by
      conv_lhs => rw [e]
      rw [substTaylorExtByZero_add Y (Y.T.KK.sub_mem hxK hbK) hbK, map_add, substTaylorExtByZero_of_mem_coeffField Y hb, coeff_C, if_neg hI, add_zero]
    have h2 := norm_coeff_substTaylorExtByZero_le Y (Y.T.KK.sub_mem hxK hbK) I
    rw [← h1, ← dist_eq_norm] at h2
    linarith

def closureRange : Subring P := (η : K →+* P).range.topologicalClosure

lemma mem_ambientField_of_mem_closureRange : ∀ x ∈ closureRange (η := η), x ∈ Y.T.KK := by
  intro x hx
  have : closure ((η : K →+* P).range : Set P) ⊆ Y.T.KK :=
    closure_minimal (by rintro _ ⟨h, rfl⟩; exact Y.T.L_le h) Y.T.closed
  exact this hx

lemma norm_coeff_substTaylorExtByZero_lt_of_mem_closureRange {x : P} (hx : x ∈ closureRange (η := η)) (hx0 : x ≠ 0) (I) (hI : I ≠ 0) :
    ‖coeff I (substTaylorExtByZero Y x)‖ < ‖x‖ := by
  have hxK := mem_ambientField_of_mem_closureRange Y x hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨b, ⟨h, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hx _ hpos
  rw [dist_eq_norm] at hd
  have hn : ‖η h‖ = ‖x‖ := by
    have := norm_sub_eq_left_of_lt hd
    rwa [sub_sub_cancel] at this
  have hh0 : h ≠ 0 := by
    rintro rfl; rw [map_zero, norm_zero] at hn; exact hpos.ne hn
  have hhK : η h ∈ Y.T.KK := Y.T.L_le h
  have hsplit : substTaylorExtByZero Y x = substTaylorExtByZero Y (η h) + substTaylorExtByZero Y (x - η h) := by
    rw [← substTaylorExtByZero_add Y hhK (Y.T.KK.sub_mem hxK hhK)]; congr 1; ring
  rw [hsplit, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [show substTaylorExtByZero Y (η h) = substTaylorHom Y ⟨η h, hhK⟩ from substTaylorExtByZero_eq_substTaylorHom Y ⟨η h, hhK⟩, substTaylorHom_map_eq_expansion]
    have := Y.T.H.cls ⟨h, IntermediateField.mem_top⟩ (fun h' => hh0 (congrArg Subtype.val h')) I hI
    rw [← hn]; exact this
  · exact (norm_coeff_substTaylorExtByZero_le Y (Y.T.KK.sub_mem hxK hhK) I).trans_lt hd

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind} {v : Valuation K ℝ≥0} {G : Ground p K v} {s e' : ℕ} (Y : GroundDescentLevel p η t j hj κ G s e')

lemma norm_coeff_substTaylorExtByZero_sum_lt_one_of_mem_closure {M : ℕ} (hh : Fin M → K) (K₂ : Subfield P) (π : Multiplicative ℝ →* Pˣ)
    (hK₂ : K₂ ≤ Y.T.K') (hK₂L : ∀ x ∈ K₂, ∀ ε > 0, ∃ h : K, ‖x - η h‖ < ε)
    (hπ : ∀ a, ((π a : Pˣ) : P) ∈ Y.T.P₀ ∧ ‖((π a : Pˣ) : P)‖ = Real.exp (Multiplicative.toAdd a))
    (hNormMaxOfInjective : ∀ (nn : ℕ) (w : Fin nn → Fin M → K₂) (γ : Fin nn → ℝ), Function.Injective γ →
        ‖∑ i, ((π (Multiplicative.ofAdd (γ i)) : Pˣ) : P) * ∑ l, (w i l : P) * η (hh l)‖ =
          ⨆ i, Real.exp (γ i) * ‖∑ l, (w i l : P) * η (hh l)‖)
    (r : Fin M → P)
    (hr : ∀ l, r l ∈ closure (((K₂ ⊔ Subfield.closure (Set.range fun a => ((π a : Pˣ) : P)) : Subfield P)) : Set P))
    (hx1 : ‖∑ l, r l * η (hh l)‖ ≤ 1) (I : Fin (n - j) →₀ ℕ) (hI : I ≠ 0) :
    ‖coeff I (substTaylorExtByZero Y (∑ l, r l * η (hh l)))‖ < 1 := by
  classical
  set π' : ℝ → P := fun γ => ((π (Multiplicative.ofAdd γ) : Pˣ) : P) with hπ'
  have hπK : ∀ γ, π' γ ∈ Y.T.K' := fun γ => Y.T.le₁ (hπ _).1
  have hπn : ∀ γ, ‖π' γ‖ = Real.exp γ := fun γ => by
    have := (hπ (Multiplicative.ofAdd γ)).2
    rwa [toAdd_ofAdd] at this
  set Rs : Subring P := Subring.closure ((K₂ : Set P) ∪ Set.range fun a => ((π a : Pˣ) : P)) with hRs
  have hRK : ∀ y ∈ Rs, y ∈ Y.T.K' := by
    intro y hy
    have : Rs ≤ Y.T.K'.toSubring := Subring.closure_le.2 (Set.union_subset (fun x hx => hK₂ hx)
      (by rintro _ ⟨a, rfl⟩; exact Y.T.le₁ (hπ a).1))
    exact this hy
  have hπR : ∀ γ, π' γ ∈ Rs := fun γ => Subring.subset_closure (Or.inr ⟨_, rfl⟩)
  have hBK : (((K₂ ⊔ Subfield.closure (Set.range fun a => ((π a : Pˣ) : P)) : Subfield P)) : Set P) ⊆ Y.T.KK := by
    have : K₂ ⊔ Subfield.closure (Set.range fun a => ((π a : Pˣ) : P)) ≤ Y.T.KK :=
      sup_le (hK₂.trans Y.T.le₂) (Subfield.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact Y.T.le₂ (Y.T.le₁ (hπ a).1)))
    exact this
  have hrK : ∀ l, r l ∈ Y.T.KK := fun l => closure_minimal hBK Y.T.closed (hr l)
  set Hs : ℝ := 1 + ∑ l, ‖η (hh l)‖ with hHs
  have hHs0 : 0 < Hs := by positivity
  have hHl : ∀ l, ‖η (hh l)‖ ≤ Hs := fun l => by
    have := Finset.single_le_sum (f := fun l => ‖η (hh l)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
    linarith
  have approx : ∀ l, ∃ b g f : P, g ∈ Rs ∧ f ∈ Rs ∧ ‖f‖ = 1 ∧ g = b * f ∧ ‖r l - b‖ < 1 / Hs ∧
      b ∈ Y.T.K' := by
    intro l
    obtain ⟨b, hbB, hb⟩ := Metric.mem_closure_iff.1 (hr l) (1 / Hs) (by positivity)
    have hbC : b ∈ Subfield.closure ((K₂ : Set P) ∪ Set.range fun a => ((π a : Pˣ) : P)) := by
      have : K₂ ⊔ Subfield.closure (Set.range fun a => ((π a : Pˣ) : P)) ≤
          Subfield.closure ((K₂ : Set P) ∪ Set.range fun a => ((π a : Pˣ) : P)) :=
        sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
          (Subfield.closure_mono Set.subset_union_right)
      exact this hbB
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hbC
    rw [dist_eq_norm] at hb
    by_cases hz0 : z = 0
    · exact ⟨y / z, 0, 1, Rs.zero_mem, Rs.one_mem, norm_one, by simp [hz0], hb,
        Y.T.K'.div_mem (hRK y hy) (hRK z hz)⟩
    · have hc : ‖π' (-Real.log ‖z‖)‖ = ‖z‖⁻¹ := by
        rw [hπn, Real.exp_neg, Real.exp_log (norm_pos_iff.2 hz0)]
      refine ⟨y / z, π' (-Real.log ‖z‖) * y, π' (-Real.log ‖z‖) * z, Rs.mul_mem (hπR _) hy,
        Rs.mul_mem (hπR _) hz, ?_, ?_, hb, Y.T.K'.div_mem (hRK y hy) (hRK z hz)⟩
      · rw [norm_mul, hc, inv_mul_cancel₀ (norm_pos_iff.2 hz0).ne']
      · field_simp
  choose b g f hg hf hf1 hgbf hb hbK using approx
  set fp : P := ∏ l, f l with hfp
  have hfp1 : ‖fp‖ = 1 := by rw [hfp, norm_prod]; simp [hf1]
  have hfpK : fp ∈ Y.T.K' := hRK _ (Rs.prod_mem fun l _ => hf l)
  set Gl : Fin M → P := fun l => g l * ∏ l' ∈ Finset.univ.erase l, f l' with hGl
  have hGlR : ∀ l, Gl l ∈ Rs := fun l => Rs.mul_mem (hg l) (Rs.prod_mem fun l' _ => hf l')
  have hbfp : ∀ l, b l * fp = Gl l := by
    intro l
    rw [hfp, ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ l), hGl]
    simp only
    rw [hgbf l]; ring
  set X : P := ∑ l, r l * η (hh l) with hX
  set err : P := ∑ l, fp * (r l - b l) * η (hh l) with herr
  set V : P := ∑ l, Gl l * η (hh l) with hV
  have hsplit : fp * X = V + err := by
    rw [hX, hV, herr, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hbfp l]; ring
  have herr1 : ‖err‖ < 1 := by
    refine norm_sum_lt_of_forall_norm_lt _ one_pos fun l => ?_
    rw [norm_mul, norm_mul, hfp1, one_mul]
    calc ‖r l - b l‖ * ‖η (hh l)‖ ≤ ‖r l - b l‖ * Hs := mul_le_mul_of_nonneg_left (hHl l) (norm_nonneg _)
      _ < 1 / Hs * Hs := mul_lt_mul_of_pos_right (hb l) hHs0
      _ = 1 := by field_simp
  have hV1 : ‖V‖ ≤ 1 := by
    have : V = fp * X + -err := by rw [hsplit]; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact herr1.le))
    rw [norm_mul, hfp1, one_mul]; exact hx1
  choose N a γ ha hGa using fun l => exists_sum_mul_eq_of_mem_closure_union_range K₂ π (hGlR l)
  set S : Finset ℝ := Finset.univ.biUnion fun l => Finset.univ.image (γ l) with hS
  have hγS : ∀ l i, γ l i ∈ S := fun l i =>
    Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  set w : ℝ → Fin M → P := fun s l => ∑ i ∈ Finset.univ.filter (fun i => γ l i = s), a l i with hw
  have hwK : ∀ s l, w s l ∈ K₂ := fun s l => K₂.sum_mem fun i _ => ha l i
  have hGw : ∀ l, Gl l = ∑ s ∈ S, w s l * π' s := fun l => by
    rw [hGa l]; exact sum_mul_comp_eq_sum_fiberwise (a l) (γ l) S (hγS l) π'
  have hVS : V = ∑ s ∈ S, π' s * ∑ l, w s l * η (hh l) := by
    rw [hV]
    simp only [hGw, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring
  set e := S.equivFin with he
  set γ' : Fin S.card → ℝ := fun i => ((e.symm i : S) : ℝ) with hγ'
  have hγ'i : Function.Injective γ' := fun i i' h => e.symm.injective (Subtype.ext h)
  set w' : Fin S.card → Fin M → K₂ := fun i l => ⟨w (γ' i) l, hwK _ _⟩ with hw'
  set vv : Fin S.card → P := fun i => ∑ l, (w' i l : P) * η (hh l) with hvv
  have hVF : V = ∑ i, π' (γ' i) * vv i := by
    rw [hVS, ← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv e _ _ fun x => by simp [hγ', hw', hvv]
  have hVn : ‖V‖ = ⨆ i, Real.exp (γ' i) * ‖vv i‖ := by
    rw [hVF]; exact hNormMaxOfInjective S.card w' γ' hγ'i
  have hvi : ∀ i, Real.exp (γ' i) * ‖vv i‖ ≤ 1 := fun i =>
    (le_ciSup (Set.finite_range fun i => Real.exp (γ' i) * ‖vv i‖).bddAbove i).trans (hVn.symm.le.trans hV1)
  have hηL : ∀ h : K, η h ∈ closureRange (η := η) := fun h =>
    Subring.le_topologicalClosure _ ⟨h, rfl⟩
  have hK₂Lc : ∀ x ∈ K₂, x ∈ closureRange (η := η) := fun x hx =>
    Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨h, hh'⟩ := hK₂L x hx ε hε
      exact ⟨η h, ⟨h, rfl⟩, by rw [dist_eq_norm]; exact hh'⟩
  have hvL : ∀ i, vv i ∈ closureRange (η := η) := fun i =>
    Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hK₂Lc _ (w' i l).2) (hηL _)
  have hvK : ∀ i, vv i ∈ Y.T.KK := fun i => mem_ambientField_of_mem_closureRange Y _ (hvL i)
  have hηK : ∀ l, η (hh l) ∈ Y.T.KK := fun l => Y.T.L_le _
  have hXK : X ∈ Y.T.KK := Y.T.KK.sum_mem fun l _ => Y.T.KK.mul_mem (hrK l) (hηK l)
  have hVK : V ∈ Y.T.KK := Y.T.KK.sum_mem fun l _ => Y.T.KK.mul_mem (Y.T.le₂ (hRK _ (hGlR l))) (hηK l)
  have herrK : err ∈ Y.T.KK := Y.T.KK.sum_mem fun l _ => Y.T.KK.mul_mem (Y.T.KK.mul_mem (Y.T.le₂ hfpK)
    (Y.T.KK.sub_mem (hrK l) (Y.T.le₂ (hbK l)))) (hηK l)
  have hfpX : substTaylorExtByZero Y (fp * X) = C fp * substTaylorExtByZero Y X := by rw [substTaylorExtByZero_mul Y (Y.T.le₂ hfpK) hXK, substTaylorExtByZero_of_mem_coeffField Y hfpK]
  have hThV : substTaylorExtByZero Y V = ∑ i, C (π' (γ' i)) * substTaylorExtByZero Y (vv i) := by
    rw [hVF, substTaylorExtByZero_sum Y _ (fun i => Y.T.KK.mul_mem (Y.T.le₂ (hπK _)) (hvK i))]
    exact Finset.sum_congr rfl fun i _ => by rw [substTaylorExtByZero_mul Y (Y.T.le₂ (hπK _)) (hvK i), substTaylorExtByZero_of_mem_coeffField Y (hπK _)]
  have hTh0 : substTaylorExtByZero Y 0 = 0 := by rw [substTaylorExtByZero, dif_pos Y.T.KK.zero_mem]; exact map_zero (substTaylorHom Y)
  have hcV : ‖coeff I (substTaylorExtByZero Y V)‖ < 1 := by
    rw [hThV, map_sum]
    refine norm_sum_lt_of_forall_norm_lt _ one_pos fun i => ?_
    rw [coeff_C_mul, norm_mul, hπn]
    by_cases hv0 : vv i = 0
    · rw [hv0, hTh0, map_zero, norm_zero, mul_zero]; exact one_pos
    · calc Real.exp (γ' i) * ‖coeff I (substTaylorExtByZero Y (vv i))‖ < Real.exp (γ' i) * ‖vv i‖ :=
            mul_lt_mul_of_pos_left (norm_coeff_substTaylorExtByZero_lt_of_mem_closureRange Y (hvL i) hv0 I hI) (Real.exp_pos _)
        _ ≤ 1 := hvi i
  have hcE : ‖coeff I (substTaylorExtByZero Y err)‖ < 1 := (norm_coeff_substTaylorExtByZero_le Y herrK I).trans_lt herr1
  have key : ‖fp * coeff I (substTaylorExtByZero Y X)‖ < 1 := by
    rw [← coeff_C_mul, ← hfpX, hsplit, substTaylorExtByZero_add Y hVK herrK, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hcV hcE)
  rwa [norm_mul, hfp1, one_mul] at key

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind} {v : Valuation K ℝ≥0} {G : Ground p K v} {s e' : ℕ} (Y : GroundDescentLevel p η t j hj κ G s e')

noncomputable def integralSubstTaylorHom : unitBallSubring Y.T.KK →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) P where
  toFun y := ⟨substTaylorHom Y ⟨y.1, y.2.1⟩, fun I => (norm_coeff_substTaylorHom_le Y _ I).trans y.2.2⟩
  map_one' := Subtype.ext (by
    show substTaylorHom Y ⟨1, _⟩ = 1
    exact map_one (substTaylorHom Y))
  map_mul' x y := Subtype.ext (by
    show substTaylorHom Y ⟨x.1 * y.1, _⟩ = substTaylorHom Y ⟨x.1, _⟩ * substTaylorHom Y ⟨y.1, _⟩
    rw [← map_mul]; rfl)
  map_zero' := Subtype.ext (by
    show substTaylorHom Y ⟨0, _⟩ = 0
    exact map_zero (substTaylorHom Y))
  map_add' x y := Subtype.ext (by
    show substTaylorHom Y ⟨x.1 + y.1, _⟩ = substTaylorHom Y ⟨x.1, _⟩ + substTaylorHom Y ⟨y.1, _⟩
    rw [← map_add]; rfl)

noncomputable def residueSeriesHom : unitBallSubring Y.T.KK →+* MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  integralSeriesReduction.comp (integralSubstTaylorHom Y)

lemma residueSeriesHom_mem_constantsSubring_iff (y : unitBallSubring Y.T.KK) :
    residueSeriesHom Y y ∈ constantsSubring (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ↔ ∀ I, I ≠ 0 → ‖coeff I (substTaylorHom Y ⟨y.1, y.2.1⟩)‖ < 1 :=
  integralSeriesReduction_mem_constantsSubring_iff (integralSubstTaylorHom Y y)

lemma residueSeriesHom_eq_zero_of_norm_lt_one (y : unitBallSubring Y.T.KK) (hy : ‖(y : P)‖ < 1) : residueSeriesHom Y y = 0 := by
  ext I
  rw [coeff_zero, residueSeriesHom, RingHom.comp_apply, coeff_integralSeriesReduction]
  exact (residue_eq_zero_iff_norm_lt_one _).2 ((norm_coeff_substTaylorHom_le Y _ I).trans_lt hy)

lemma residueSeriesHom_mem_constantsSubring_of_mem_coeffField (y : unitBallSubring Y.T.KK) (hy : (y : P) ∈ Y.T.K') : residueSeriesHom Y y ∈ constantsSubring (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
  classical
  rw [residueSeriesHom_mem_constantsSubring_iff]
  intro I hI
  rw [show (⟨y.1, y.2.1⟩ : Y.T.KK) = ⟨y.1, Y.T.le₂ hy⟩ from rfl, substTaylorHom_coeffField Y ⟨y.1, hy⟩, coeff_C, if_neg hI,
    norm_zero]
  exact zero_lt_one

lemma isRestricted_of_mem_span_range_expansion {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P} (hf : f ∈ Submodule.span Y.T.K' (Set.range Y.T.H.ex)) : Desingularization.NonarchimedeanAnalysis.IsRestricted f := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact Y.T.H.restr g
  | zero => exact Desingularization.LogResolution.AdditivePolynomials.IntegralSeriesReduction.isRestricted_zero
  | add x y _ _ hx hy => exact isRestricted_add hx hy
  | smul c x _ hx => rw [Subfield.smul_def]; exact isRestricted_smul _ hx

lemma exists_substTaylorHom_eq_of_mem_span {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P} (hf : f ∈ Submodule.span Y.T.K' (Set.range Y.T.H.ex)) :
    ∃ y : Y.T.KK, (y : P) ∈ Subring.closure ((Y.T.K' : Set P) ∪ Set.range η) ∧ substTaylorHom Y y = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    refine ⟨⟨η g.1, Y.T.L_le g.1⟩, Subring.subset_closure (Or.inr ⟨g.1, rfl⟩), ?_⟩
    exact substTaylorHom_map_eq_expansion Y g.1
  | zero => exact ⟨0, Subring.zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, Subring.add_mem _ ha hb, map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨⟨c, Y.T.le₂ c.2⟩ * a, Subring.mul_mem _ (Subring.subset_closure (Or.inl c.2)) ha, ?_⟩
    rw [map_mul, substTaylorHom_coeffField, Subfield.smul_def, smul_eq_C_mul]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} {v : Valuation K ℝ≥0}
  {G : Ground p K v} {T : GroundSetting p η n n' j G}

lemma exists_mvPolynomial_norm_sub_eval₂_le_half (F : CoeffFrame T) {y : P} (hy : y ∈ T.toUltrametricSetting.adjoinRangeClosure) (hy1 : ‖y‖ ≤ 1) :
    ∃ Q : MvPolynomial (Fin F.M) T.K', (∀ I, ‖((Q.coeff I : T.K') : P)‖ ≤ 1) ∧
      ‖y - MvPolynomial.eval₂ T.K'.subtype F.x Q‖ ≤ 1 / 2 := by
  classical
  obtain ⟨c, hcr, hcK, hcy⟩ := F.aff y hy
  have hc1 : ∀ I, ‖coeff I c‖ ≤ 1 := fun I => (hcK I).2.trans hy1
  set S := (hcr (1 / 2) (by norm_num)).toFinset with hS
  let Q : MvPolynomial (Fin F.M) T.K' :=
    ∑ I ∈ S, MvPolynomial.monomial I ⟨coeff I c, (hcK I).1⟩
  have hQc : ∀ I, Q.coeff I = if I ∈ S then ⟨coeff I c, (hcK I).1⟩ else 0 := by
    intro I
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  refine ⟨Q, fun I => ?_, ?_⟩
  · rw [hQc]; split_ifs
    · exact hc1 I
    · simp
  have hx := F.x_le
  set tm : (Fin F.M →₀ ℕ) → P := fun I => coeff I c * I.prod fun m e => F.x m ^ e with htm
  have htm_le : ∀ I, ‖tm I‖ ≤ ‖coeff I c‖ := by
    intro I
    rw [htm, norm_mul]
    have := (norm_finsuppProd_pow_sub_le I F.x (fun _ => 0) zero_le_one hx (fun _ => by simp)
      (fun i => by simpa using hx i)).2.1
    nlinarith [norm_nonneg (coeff I c)]
  have hsum : Summable tm := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε =>
    (hcr ε hε).subset fun I hI => (show ε ≤ ‖tm I‖ from hI).trans (htm_le I)
  have hQx : MvPolynomial.eval₂ T.K'.subtype F.x Q = ∑ I ∈ S, tm I := by
    simp only [Q, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, tm]
    rfl
  have hy' : y = ∑' I, tm I := hcy.symm
  rw [hQx, hy', ← hsum.sum_add_tsum_compl (s := S), add_sub_cancel_left]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by norm_num) fun I => ?_
  have hI : (I : Fin F.M →₀ ℕ) ∉ S := I.2
  have hI' : ¬ (1 / 2 ≤ ‖coeff (I : Fin F.M →₀ ℕ) c‖) := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
  have hI := lt_of_not_ge hI'
  exact (htm_le I).trans hI.le

end
end TaylorSubstitutionResidue

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.TaylorSubstitutionResidue in
theorem noLowerTriangularFrameNearOfGaussCompositumClosure (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] : NoLowerTriangularFrameNearOfGaussCompositumClosure k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs hjn F hO K₂ π A'' hK₂ hK₂L hπ hG hNormMaxOfInjective hA hdiag
    htri hW
  classical
  have : CompleteSpace P := Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.completeSpace_of_sphericallyComplete Y.T.big.sph
  have : IsDomain (MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) := NoZeroDivisors.to_isDomain _
  set ηv : Fin F.M → P := fun l => η (F.h l) with hηv
  have hx : F.x = F.A.mulVec ηv := funext fun a => by rw [F.x_eq]; rfl
  have hdetA : F.A.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular F.A (by intro i l h; exact F.tri i l (OrderDual.toDual_lt_toDual.1 h))]
    exact Finset.prod_ne_zero_iff.2 fun a _ => (F.diag a).2
  have hdetA'' : A''.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular A'' (by intro i l h; exact htri i l (OrderDual.toDual_lt_toDual.1 h))]
    exact Finset.prod_ne_zero_iff.2 fun a _ => hdiag a
  have hUA : IsUnit F.A.det := isUnit_iff_ne_zero.2 hdetA
  have hUA'' : IsUnit A''.det := isUnit_iff_ne_zero.2 hdetA''
  set x'' : Fin F.M → P := A''.mulVec ηv with hx''
  have hx''x : x'' = (A'' * F.A⁻¹).mulVec F.x := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUA, Matrix.mul_one]
  have hxx'' : F.x = (F.A * A''⁻¹).mulVec x'' := by
    rw [hx'', Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUA'', Matrix.mul_one, hx]
  have hx''1 : ∀ m, ‖x'' m‖ ≤ 1 := by
    intro m
    rw [hx''x]
    show ‖∑ a, (A'' * F.A⁻¹) m a * F.x a‖ ≤ 1
    exact norm_sum_le_one_of_forall_norm_le_one _ fun a => by
      rw [norm_mul]; exact mul_le_one₀ (hW m a).1 (norm_nonneg _) (F.x_le a)
  have hsub := hA
  have hgood'' : ∀ m I, I ≠ 0 → ‖coeff I (substTaylorExtByZero Y (x'' m))‖ < 1 := fun m I hI =>
    norm_coeff_substTaylorExtByZero_sum_lt_one_of_mem_closure Y F.h K₂ π hK₂ hK₂L hπ hNormMaxOfInjective (fun l => A'' m l) (hsub m) (hx''1 m) I hI
  set Q : Subfield P := Y.T.K'.topologicalClosure with hQ
  have hQc : ∀ x, x ∈ Q ↔ x ∈ closure (Y.T.K' : Set P) := fun x => Iff.rfl
  have hB'K : (((K₂ ⊔ Subfield.closure (Set.range fun a => ((π a : Pˣ) : P)) : Subfield P)) : Set P)
      ⊆ Y.T.K' := sup_le hK₂ (Subfield.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact Y.T.le₁ (hπ a).1))
  have hA''Q : ∀ a l, A'' a l ∈ Q := fun a l => (hQc _).2 (closure_mono hB'K (hA a l))
  have hAQ : ∀ a l, F.A a l ∈ Q := fun a l => (hQc _).2 (subset_closure (F.A_mem a l))
  have hNQ : ∀ a m, (F.A * A''⁻¹) a m ∈ Q := fun a m => by
    rw [Matrix.mul_apply]; exact Q.sum_mem fun l _ => Q.mul_mem (hAQ a l) (inv_apply_mem_of_forall_mem Q A'' hA''Q l m)
  have hQK : ∀ x ∈ Q, x ∈ Y.T.KK := fun x hx =>
    closure_minimal (fun y hy => Y.T.le₂ hy) Y.T.closed ((hQc x).1 hx)
  have hηK : ∀ l, ηv l ∈ Y.T.KK := fun l => Y.T.L_le _
  have hx''K : ∀ m, x'' m ∈ Y.T.KK := fun m => by
    show ∑ l, A'' m l * ηv l ∈ Y.T.KK
    exact Y.T.KK.sum_mem fun l _ => Y.T.KK.mul_mem (hQK _ (hA''Q m l)) (hηK l)
  have hxgood : ∀ a I, I ≠ 0 → ‖coeff I (substTaylorExtByZero Y (F.x a))‖ < 1 := by
    intro a I hI
    have e : F.x a = ∑ m, (F.A * A''⁻¹) a m * x'' m := by rw [hxx'']; rfl
    rw [e, substTaylorExtByZero_sum Y _ (fun m => Y.T.KK.mul_mem (hQK _ (hNQ a m)) (hx''K m)), map_sum]
    refine norm_sum_lt_of_forall_norm_lt _ one_pos fun m => ?_
    rw [substTaylorExtByZero_mul Y (hQK _ (hNQ a m)) (hx''K m), substTaylorExtByZero_of_mem_closure Y ((hQc _).1 (hNQ a m)) (hQK _ (hNQ a m)),
      coeff_C_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (hW a m).2 (norm_nonneg _) (hgood'' m I hI)
  have hxO : ∀ a', F.x a' ∈ unitBallSubring Y.T.KK := fun a' =>
    ⟨by rw [F.x_eq]; exact Y.T.KK.sum_mem fun l _ => Y.T.KK.mul_mem (Y.T.le₂ (F.A_mem a' l)) (hηK l),
      F.x_le a'⟩
  have hxC : ∀ a', residueSeriesHom Y ⟨F.x a', hxO a'⟩ ∈ constantsSubring (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    intro a'
    rw [residueSeriesHom_mem_constantsSubring_iff]
    intro I hI
    have := hxgood a' I hI
    rwa [show substTaylorExtByZero Y (F.x a') = substTaylorHom Y ⟨F.x a', (hxO a').1⟩ from substTaylorExtByZero_eq_substTaylorHom Y ⟨F.x a', (hxO a').1⟩] at this
  have hl : 0 < n - j := by omega
  obtain ⟨ys, hys1, hys2⟩ := Y.T.indep
  obtain ⟨W, hWc, hW'⟩ := exists_substTaylorHom_eq_of_mem_span Y (hys1 ⟨0, hl⟩).1
  have hW1 : ‖(W : P)‖ ≤ 1 := by
    have := (hys1 ⟨0, hl⟩).2 0
    rwa [coeff_zero_eq_constantCoeff_apply, ← hW', constantCoeff_substTaylorHom] at this
  obtain ⟨Qp, hQ1, hQ2⟩ := exists_mvPolynomial_norm_sub_eval₂_le_half F (show (W : P) ∈ Y.T.toUltrametricSetting.adjoinRangeClosure from subset_closure hWc) hW1
  let qO : unitBallSubring Y.T.KK := ∑ d ∈ Qp.support,
    (⟨((Qp.coeff d : Y.T.K') : P), Y.T.le₂ (Qp.coeff d).2, hQ1 d⟩ : unitBallSubring Y.T.KK) *
      ∏ i ∈ d.support, (⟨F.x i, hxO i⟩ : unitBallSubring Y.T.KK) ^ d i
  have hqO : (qO : P) = MvPolynomial.eval₂ Y.T.K'.subtype F.x Qp := by
    rw [MvPolynomial.eval₂_eq]
    simp [qO]
  have hqC : residueSeriesHom Y qO ∈ constantsSubring (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    have : qO ∈ (constantsSubring (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)).comap (residueSeriesHom Y) :=
      Subring.sum_mem _ fun d _ => Subring.mul_mem _ (residueSeriesHom_mem_constantsSubring_of_mem_coeffField Y _ (Qp.coeff d).2)
        (Subring.prod_mem _ fun i _ => Subring.pow_mem _
          (show (⟨F.x i, hxO i⟩ : unitBallSubring Y.T.KK) ∈ (constantsSubring (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)).comap (residueSeriesHom Y) from hxC i) _)
    exact this
  let wO : unitBallSubring Y.T.KK := ⟨W, W.2, hW1⟩
  have hdiff : ‖((wO - qO : unitBallSubring Y.T.KK) : P)‖ < 1 := by
    show ‖(W : P) - (qO : P)‖ < 1
    rw [hqO]
    exact lt_of_le_of_lt hQ2 (by norm_num)
  have hwC : residueSeriesHom Y wO ∈ constantsSubring (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    have : wO = (wO - qO) + qO := by abel
    rw [this, map_add, residueSeriesHom_eq_zero_of_norm_lt_one Y _ hdiff, zero_add]
    exact hqC
  rw [residueSeriesHom_mem_constantsSubring_iff] at hwC
  have hlt : ∀ I, I ≠ 0 → ‖coeff I (ys ⟨0, hl⟩)‖ < 1 := by
    intro I hI
    have := hwC I hI
    rwa [show (⟨wO.1, wO.2.1⟩ : Y.T.KK) = W from rfl, hW'] at this
  have hres : Desingularization.NonarchimedeanAnalysis.IsRestricted (ys ⟨0, hl⟩) := isRestricted_of_mem_span_range_expansion Y (hys1 ⟨0, hl⟩).1
  have hf : Desingularization.NonarchimedeanAnalysis.supNorm (ys ⟨0, hl⟩ - C (constantCoeff (ys ⟨0, hl⟩))) < 1 := by
    refine supNorm_lt_one (isRestricted_sub_C hres _) fun I => ?_
    by_cases hI : I = 0
    · subst hI; simp
    · rw [map_sub, coeff_C, if_neg hI, sub_zero]; exact hlt I hI
  have key := hys2 (MvPolynomial.X ⟨0, hl⟩ - MvPolynomial.C (constantCoeff (ys ⟨0, hl⟩)))
    (Finsupp.single ⟨0, hl⟩ 1)
  have hc1 : (MvPolynomial.X ⟨0, hl⟩ - MvPolynomial.C (constantCoeff (ys ⟨0, hl⟩)) :
      MvPolynomial (Fin (n - j)) P).coeff (Finsupp.single ⟨0, hl⟩ 1) = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
      if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm, sub_zero, if_pos rfl]
  have hae : MvPolynomial.aeval ys (MvPolynomial.X ⟨0, hl⟩ - MvPolynomial.C (constantCoeff (ys ⟨0, hl⟩))) =
      ys ⟨0, hl⟩ - C (constantCoeff (ys ⟨0, hl⟩)) := by
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  rw [hc1, hae, norm_one] at key
  linarith

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
