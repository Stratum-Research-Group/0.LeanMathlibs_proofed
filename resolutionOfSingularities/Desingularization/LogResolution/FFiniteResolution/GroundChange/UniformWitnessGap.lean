import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
import Desingularization.LogResolution.IsometricExtensions.DistanceGap
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.IsometricExtensions.GraphPointExistence
import Desingularization.LogResolution.IsometricExtensions.GraphPointFamily
import Desingularization.LogResolution.IsometricExtensions.GraphPointsFiniteSeparated
import Desingularization.LogResolution.IsometricExtensions.LimitLattice
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
open scoped NNReal Topology TensorProduct
open Filter
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.Ultralimits Desingularization.LogResolution.FiberSystems.MatrixDistance

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace GaussRealizationTensor
variable {k : Type u} [Field k] {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}
  {A : GenericAnchor (p := p) G β} {Kh : Subfield G.E} (D : GaussExtension A Kh)

lemma emb_mem_extendedField {a : G.E} (ha : a ∈ Kh) : D.emb a ∈ D.EP := by
  have : D.emb a ∈ (D.EP : Set D.KbP) := by
    rw [D.EP_eq]; exact subset_closure (Subfield.subset_closure (Or.inl ⟨a, ha, rfl⟩))
  exact this

lemma taylorAnchor_mem_extendedField (c : A.kst) : D.alP c ∈ D.EP := by
  have : D.alP c ∈ (D.EP : Set D.KbP) := by
    rw [D.EP_eq]; exact subset_closure (Subfield.subset_closure (Or.inr ⟨c, rfl⟩))
  exact this

variable {l : ℝ} {z : D.KbP ⊗[D.EP] D.KbP → ℝ}

noncomputable def mulBilinear (R : GaussRealization D l z) : G.E →+ G.E →+ R.H :=
  AddMonoidHom.mk' (fun a => (AddMonoidHom.mulLeft (R.ι₁ (D.emb a))).comp (R.ι₂.comp D.emb).toAddMonoidHom)
    (by intro a b; ext c; simp [add_mul])

noncomputable def tensorLift (R : GaussRealization D l z) : G.E ⊗[Kh] G.E →+ R.H :=
  TensorProduct.liftAddHom (mulBilinear D R) (by
    intro r a b
    have hr : R.ι₁ (D.emb (r : G.E)) = R.ι₂ (D.emb (r : G.E)) := R.agree _ (emb_mem_extendedField D r.2)
    simp only [mulBilinear, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.coe_mulLeft, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, RingHom.coe_comp,
      Subfield.smul_def, smul_eq_mul, map_mul, hr]
    ring)

noncomputable def toGaussRealization (R : GaussRealization D l z) : Desingularization.LogResolution.FiberSystems.GaussRealization Kh l (fun t => ‖tensorLift D R t‖) where
  H := R.H
  baseSubfield := R.algClosedSubfield
  isAlgClosed_baseSubfield := R.isAlgClosed_algClosedSubfield
  isClosed_baseSubfield := R.isClosed_algClosedSubfield
  ι₁ := R.ι₁.comp D.emb
  ι₂ := R.ι₂.comp D.emb
  iso := ⟨fun a => by simp [R.iso.1, D.emb_iso], fun a => by simp [R.iso.2, D.emb_iso]⟩
  mem := fun a => R.mem _
  agree := fun a ha => R.agree _ (emb_mem_extendedField D ha)
  real := fun n a b => by
    simp [tensorLift, map_sum, TensorProduct.liftAddHom_tmul, mulBilinear]
  x := R.x
  gauss := R.gauss

lemma norm_sub_le_max_of_norm_sub_le_mul {H : Type u} [NormedField H] [IsUltrametricDist H] (t₁ t₂ i₁ i₂ : H) {ρ r' n : ℝ}
    (hn0 : 0 ≤ n) (hn1 : n ≤ 1) (h₁ : ‖t₁ - i₁‖ ≤ ρ * n) (h₂ : ‖t₂ - i₂‖ ≤ ρ * n) (h₃ : ‖i₂ - i₁‖ ≤ r') :
    ‖t₂ - t₁‖ ≤ max (max ρ 0) r' := by
  have hρn : ρ * n ≤ max ρ 0 := by
    rcases le_total 0 ρ with h | h
    · exact (mul_le_of_le_one_right h hn1).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg h hn0).trans (le_max_right _ _)
  have e : t₂ - t₁ = (t₂ - i₂) + ((i₂ - i₁) + -(t₁ - i₁)) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (h₂.trans hρn).trans (le_max_left _ _)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact h₃.trans (le_max_right _ _)
  · rw [norm_neg]; exact (h₁.trans hρn).trans (le_max_left _ _)

lemma norm_embRight_sub_embLeft_le_radius (R : GaussRealization D l z) (c : A.kst) :
    ‖R.ι₂ (D.emb (A.al c)) - R.ι₁ (D.emb (A.al c))‖ ≤ D.ρ' := by
  set y := D.emb (A.al c) - D.alP c
  have hag : R.ι₁ (D.alP c) = R.ι₂ (D.alP c) := R.agree _ (taylorAnchor_mem_extendedField D c)
  have e : R.ι₂ (D.emb (A.al c)) - R.ι₁ (D.emb (A.al c)) = R.ι₂ y + -(R.ι₁ y) := by
    simp only [y, map_sub, hag]; ring
  have hy : ‖y‖ ≤ D.ρ' := by rw [norm_sub_rev]; exact D.alP_le c
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [R.iso.2]; exact hy
  · rw [norm_neg, R.iso.1]; exact hy

end GaussRealizationTensor

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GaussRealizationTensor

section
variable {k : Type u} [Field k] {p j : ℕ} {P : Type u} [NormedField P] [Algebra k P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}
  {β : Fin j → G.O} {Kh : Subfield G.E} {γ : ℝ} (L : TowerLevel p G β Kh γ)
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] [IsAlgClosed H]

private lemma det_map_ne_zero_of_isFramed {m₀ : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E} (hF : IsFramed G M) (T : G.E →+* H) :
    (M.map T).det ≠ 0 := by
  have hdet : (M.map T).det = T M.det := (RingHom.map_det T M).symm
  rw [hdet, map_ne_zero]
  have hlt : M.BlockTriangular OrderDual.toDual := fun a l hal => hF.1 a l hal
  rw [Matrix.det_of_isLowerTriangular M hlt, Finset.prod_ne_zero_iff]
  intro a _
  obtain ⟨c, hc, hMc⟩ := hF.2 a
  rw [hMc]
  have hu : IsUnit (algebraMap P G.O c) := (IsUnit.mk0 c hc).map _
  exact (hu.map G.ψ).ne_zero

private theorem mem_of_isGraphPoint_of_matrixDistanceLE {m₀ r : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E} {b : Fin r → G.E} {c c₂ ρ : ℝ}
    (hF : IsFramed G M) (hsep : Desingularization.NonarchimedeanAnalysis.Polydisc.SeparatesPartners G β M b c) (hρ : ρ < 1) (hc₂ : c₂ * c₂ ≤ c)
    (H₀ K : Subfield H) (hH₀K : H₀ ≤ K) (hK : IsClosed (K : Set H)) (hH₀ : IsClosed (H₀ : Set H))
    (hnt : ∃ a ∈ H₀, a ≠ 0 ∧ ‖a‖ ≠ 1)
    (ι : G.E →+* H) (hι : ∀ a, ι a ∈ H₀) (x : Fin j → H) (hx : ∀ m, x m ∈ H₀)
    (hPF : ∀ e T, L.IsGraphPoint ι x e T → Desingularization.LogResolution.FiberSystems.IsIsometric T ∧ (∀ a, ‖T a - ι a‖ ≤ ρ * ‖a‖) ∧
      (∀ c : P, T (G.ψ (algebraMap P G.O c)) = ι (G.ψ (algebraMap P G.O c))) ∧
      (∀ m, T (G.ψ (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum x (map ι (L.tn m))))
    (e : Fin j → H) (T : G.E →+* H) (hP : L.IsGraphPoint ι x e T)
    (hsepE : ∀ m, IsSeparable H₀ (e m))
    (hT : ∀ a, T a ∈ H₀ ⊔ Subfield.closure (Set.range e))
    (T' : G.E →+* H) (hT' : ∀ a, T' a ∈ K)
    (hb : ∀ s, T (b s) = T' (b s)) (hdl : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T T' c₂) (m : Fin j) : e m ∈ K := by
  have hsepK : ∀ m, IsSeparable K (e m) := fun m => isSeparable_of_le hH₀K (hsepE m)
  refine mem_of_forall_root_minpoly_eq K (e m) (hsepK m) fun y hy => ?_
  set Lf := IntermediateField.adjoin K (Set.range e) with hLf
  have hK' : ∀ s ∈ Set.range e, IsIntegral K s ∧
      Polynomial.Splits ((minpoly K s).map (algebraMap K H)) := by
    rintro _ ⟨m', rfl⟩; exact ⟨(hsepK m').isIntegral, IsAlgClosed.splits _⟩
  have hxm : e m ∈ Lf := IntermediateField.subset_adjoin K _ ⟨m, rfl⟩
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval hK' hxm hy
  have : Algebra.IsAlgebraic K Lf := IntermediateField.isAlgebraic_adjoin fun s hs => (hK' s hs).1
  obtain ⟨a₀, ha₀, ha₀0, ha₀1⟩ := hnt
  have hiso : ∀ z : Lf, ‖φ z‖ = ‖(z : H)‖ := norm_algHom_apply_eq K hK ⟨a₀, hH₀K ha₀, ha₀0, ha₀1⟩ Lf φ
  have memL : ∀ z ∈ K, z ∈ Lf := fun z hz => by
    exact IntermediateField.algebraMap_mem Lf (⟨z, hz⟩ : K)
  have memE : ∀ m', e m' ∈ Lf := fun m' => IntermediateField.subset_adjoin K _ ⟨m', rfl⟩
  have memT : ∀ a, T a ∈ Lf := fun a => by
    have hle : H₀ ⊔ Subfield.closure (Set.range e) ≤ Lf.toSubfield :=
      sup_le (fun z hz => memL z (hH₀K hz))
        ((Subfield.closure_le).mpr fun z ⟨m', hm'⟩ => hm' ▸ memE m')
    exact hle (hT a)
  have fix : ∀ z (hz : z ∈ K), φ ⟨z, memL z hz⟩ = z := fun z hz => by
    have h1 : (algebraMap K Lf ⟨z, hz⟩) = ⟨z, memL z hz⟩ := Subtype.ext rfl
    rw [← h1]; exact φ.commutes _
  let valR : Lf →+* H := Lf.val.toRingHom
  let φR : Lf →+* H := φ.toRingHom
  have fixR : ∀ z (hz : z ∈ K), φR ⟨z, memL z hz⟩ = z := fix
  have hisoR : ∀ z, ‖φR z‖ = ‖valR z‖ := hiso
  let ιL : G.E →+* Lf := ι.codRestrict Lf (fun a => memL _ (hH₀K (hι a)))
  let TL : G.E →+* Lf := T.codRestrict Lf memT
  let T'L : G.E →+* Lf := T'.codRestrict Lf (fun a => memL _ (hT' a))
  let yL : Fin j → Lf := fun m' => ⟨e m', memE m'⟩
  have hvι : valR.comp ιL = ι := RingHom.ext fun _ => rfl
  have hφι : φR.comp ιL = ι := RingHom.ext fun a => fixR _ (hH₀K (hι a))
  have hvT : valR.comp TL = T := RingHom.ext fun _ => rfl
  have hvT' : valR.comp T'L = T' := RingHom.ext fun _ => rfl
  have hφT' : φR.comp T'L = T' := RingHom.ext fun a => fixR _ (hT' a)
  have tr : ∀ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) (v : H) (hv : v ∈ Lf), Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι f) = v →
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun m' => φR (yL m')) (map ι f) = φR ⟨v, hv⟩ := by
    intro f v hv hev
    have h1 : map valR (map ιL f) = map ι f := by
      rw [← hvι]; ext I; simp [coeff_map]
    have h2 : map φR (map ιL f) = map ι f := by
      rw [← hφι]; ext I; simp [coeff_map]
    rw [← h2]
    refine evalTsum_map_eq_of_norm_eq valR φR hisoR yL (map ιL f) ⟨v, hv⟩ ?_
    rw [h1]; exact hev
  have hP'' : L.IsGraphPoint ι x (fun m' => φR (yL m')) (φR.comp TL) := by
    refine ⟨fun m' => ?_, fun m' => ?_, fun a => ?_⟩
    · rw [hisoR]; exact hP.1 m'
    · have hv : Desingularization.NonarchimedeanAnalysis.evalTsum x (map (ι.comp L.σ) (L.s m')) ∈ H₀ :=
        evalTsum_mem_of_isClosed H₀ hH₀ hx fun I => by rw [coeff_map]; exact hι _
      rw [tr _ _ (memL _ (hH₀K hv)) (hP.2.1 m'), fixR _ (hH₀K hv)]
    · exact (tr _ _ (memT a) (hP.2.2 a).symm).symm
  obtain ⟨hTi, hTd, hTc, hTβ⟩ := hPF e T hP
  obtain ⟨hTi'', hTd'', hTc'', hTβ''⟩ := hPF _ _ hP''
  have hpart : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β ρ T (φR.comp TL) := by
    refine ⟨⟨fun a => ⟨hTi a, hTi'' a⟩, fun c => (hTc c).trans (hTc'' c).symm,
      fun m' => (hTβ m').trans (hTβ'' m').symm⟩, fun a => ?_⟩
    have h := IsUltrametricDist.norm_add_le_max ((φR.comp TL) a - ι a) (-(T a - ι a))
    rw [norm_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at h
    exact h.trans (max_le (hTd'' a) (hTd a))
  have hb'' : ∀ s, T (b s) = (φR.comp TL) (b s) := fun s => by
    have h1 : TL (b s) = ⟨T' (b s), memL _ (hT' (b s))⟩ := Subtype.ext (hb s)
    show T (b s) = φR (TL (b s))
    rw [h1, fixR _ (hT' (b s)), hb s]
  have hdl1 : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (valR.comp TL) (valR.comp T'L) c₂ := by rw [hvT, hvT']; exact hdl
  have hdl2 := matrixDistanceLE_comp_of_norm_eq valR φR hisoR TL T'L hdl1
  rw [hφT'] at hdl2
  have hdl3 : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T (φR.comp TL) c :=
    matrixDistanceLE_mono (matrixDistanceLE_trans hdl (matrixDistanceLE_symm hdl2) (det_map_ne_zero_of_isFramed hF T')) hc₂
  have heq := hsep H T (φR.comp TL) ρ hρ hpart hb'' hdl3
  have hu := apply_embedding_coordinate_of_isGraphPoint L hP m
  have hu'' := apply_embedding_coordinate_of_isGraphPoint L hP'' m
  rw [← heq, hu] at hu''
  have hem : e m = φR (yL m) := add_left_cancel hu''
  rw [hem]; exact hφ.symm

end

theorem existsUniformWitnessGap_of_graphPointsFiniteSeparated {k : Type u} [Field k] {p : ℕ} (hPF : GraphPointsFiniteSeparated k p) (hD : AlmostOrthonormalPBasisOverGaussPoint k p) :
    ExistsUniformWitnessGap k p := by
  intro j P _ _ _ G β hHP A m₀ r M b c hF hW _hRel hc hS
  obtain ⟨a, C₀, t₀, hC₀, ht₀, hWin⟩ := hW
  obtain ⟨hc₂1, hc₂t, hc₂sq, hc₂c, hδ0, hCμ⟩ :=
    distanceGap_constant_bounds hc hC₀ ht₀ ((j * p ^ a : ℕ) : ℝ) (Nat.cast_nonneg _)
  set c₂ : ℝ := min (Real.sqrt c) ((1 + Real.exp t₀) / 2) with hc₂def
  set δ : ℝ := Real.log c₂ / (2 * C₀ * (((j * p ^ a : ℕ) : ℝ) + 1)) with hδ
  set μ : ℝ := ((j * p ^ a : ℕ) : ℝ) * δ with hμ
  have hμ0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) hδ0.le
  refine ⟨Real.exp (C₀ * μ), c₂, Real.exp (-δ), Real.one_le_exp (mul_nonneg hC₀.le hμ0), ?_, hc₂c, ?_, ?_⟩
  · calc Real.exp (C₀ * μ) < Real.exp (Real.log c₂) := Real.exp_lt_exp.mpr hCμ
      _ = c₂ := Real.exp_log (by linarith)
  · calc Real.exp (-δ) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  intro Kh γ l Lv D hKh hcP hβ hl₀ hl hlγ hγ hγ1 z R0 hwit
  let R := toGaussRealization D R0
  obtain ⟨e₁, e₂, T₁, T₂, hP₁, hP₂, hb, hdl⟩ : Lv.DistanceLe M b R c₂ := hwit
  show Lv.DistanceLe M b R _
  obtain ⟨ρ, s₀, hρ, hs₀, hpt⟩ := hPF j P G β hHP Kh γ l Lv hKh hcP hβ hl hlγ hγ hγ1
  have hxl : ‖R.x‖ ≤ l := (pi_norm_le_iff_of_nonneg hl.le).mpr fun m => (R.gauss.1 m).le
  have hpt₁ := (hpt R.H R.ι₁ R.x R.iso.1 hxl).1
  have hpt₂ := (hpt R.H R.ι₂ R.x R.iso.2 hxl).1
  have hD' := hD j P G β hHP Kh γ l Lv hKh hcP hβ hl hlγ hγ hγ1 _ R
  let H₀ : Subfield R.H := (R.baseSubfield ⊔ Subfield.closure (Set.range R.x)).topologicalClosure
  have hH₀eq : (H₀ : Set R.H) =
      closure ((R.baseSubfield ⊔ Subfield.closure (Set.range R.x) : Subfield R.H) : Set R.H) := rfl
  have hH₀c : IsClosed (H₀ : Set R.H) := Subfield.isClosed_topologicalClosure _
  have hOm : ∀ y ∈ R.baseSubfield, y ∈ H₀ := fun y hy =>
    Subfield.le_topologicalClosure _ ((le_sup_left : R.baseSubfield ≤ R.baseSubfield ⊔ Subfield.closure (Set.range R.x)) hy)
  have hxH₀ : ∀ m, R.x m ∈ H₀ := fun m => Subfield.le_topologicalClosure _
    ((le_sup_right : Subfield.closure (Set.range R.x) ≤ R.baseSubfield ⊔ Subfield.closure (Set.range R.x))
      (Subfield.subset_closure ⟨m, rfl⟩))
  have hι₁ : ∀ a, R.ι₁ a ∈ H₀ := fun a => hOm _ (R.mem a).1
  have hι₂ : ∀ a, R.ι₂ a ∈ H₀ := fun a => hOm _ (R.mem a).2
  have hnt : ∃ y ∈ H₀, y ≠ 0 ∧ ‖y‖ ≠ 1 := by
    obtain ⟨c', hc'⟩ := hHP.big.onto 2 (by norm_num)
    have hn : ‖R.ι₁ (G.ψ (algebraMap P G.O c'))‖ = 2 := by
      rw [R.iso.1, norm_embedding_algebraMap, hc']
    refine ⟨_, hι₁ (G.ψ (algebraMap P G.O c')), fun h0 => ?_, by rw [hn]; norm_num⟩
    rw [h0, norm_zero] at hn; norm_num at hn
  obtain ⟨hsep₁, hcl₁, hT₁, hbas₁⟩ :=
    hD' H₀ (H₀ ⊔ Subfield.closure (Set.range e₁)) R.ι₁ e₁ T₁ (Or.inl rfl) hP₁ hH₀eq rfl
  obtain ⟨hsep₂, hcl₂, hT₂, -⟩ :=
    hD' H₀ (H₀ ⊔ Subfield.closure (Set.range e₂)) R.ι₂ e₂ T₂ (Or.inr rfl) hP₂ hH₀eq rfl
  have h12 : ∀ m, e₁ m ∈ H₀ ⊔ Subfield.closure (Set.range e₂) :=
    mem_of_isGraphPoint_of_matrixDistanceLE Lv hF hS hρ hc₂sq H₀ _ le_sup_left hcl₂ hH₀c hnt R.ι₁ hι₁ R.x hxH₀
      (fun e T h => ⟨(hpt₁ e T h).2.1, (hpt₁ e T h).2.2.1, (hpt₁ e T h).2.2.2.1, (hpt₁ e T h).2.2.2.2.1⟩)
      e₁ T₁ hP₁ hsep₁ hT₁ T₂ hT₂ hb hdl
  have h21 : ∀ m, e₂ m ∈ H₀ ⊔ Subfield.closure (Set.range e₁) :=
    mem_of_isGraphPoint_of_matrixDistanceLE Lv hF hS hρ hc₂sq H₀ _ le_sup_left hcl₁ hH₀c hnt R.ι₂ hι₂ R.x hxH₀
      (fun e T h => ⟨(hpt₂ e T h).2.1, (hpt₂ e T h).2.2.1, (hpt₂ e T h).2.2.2.1, (hpt₂ e T h).2.2.2.2.1⟩)
      e₂ T₂ hP₂ hsep₂ hT₂ T₁ hT₁ (fun s => (hb s).symm) (matrixDistanceLE_symm hdl)
  have hEq : H₀ ⊔ Subfield.closure (Set.range e₁) = H₀ ⊔ Subfield.closure (Set.range e₂) :=
    le_antisymm
      (sup_le le_sup_left (Subfield.closure_le.mpr (by rintro _ ⟨m, rfl⟩; exact h12 m)))
      (sup_le le_sup_left (Subfield.closure_le.mpr (by rintro _ ⟨m, rfl⟩; exact h21 m)))
  set Hf := H₀ ⊔ Subfield.closure (Set.range e₁) with hHf
  obtain ⟨-, -, hT₂f, hbas₂f⟩ := hD' H₀ Hf R.ι₂ e₂ T₂ (Or.inr rfl) hP₂ hH₀eq hEq
  have : CompleteSpace Hf := hcl₁.completeSpace_coe
  let T₁' : G.E →+* Hf := T₁.codRestrict Hf hT₁
  let T₂' : G.E →+* Hf := T₂.codRestrict Hf hT₂f
  have hsub : ∀ y : Hf, ‖Hf.subtype y‖ = ‖y‖ := fun y => rfl
  have hc1 : Hf.subtype.comp T₁' = T₁ := RingHom.ext fun _ => rfl
  have hc2 : Hf.subtype.comp T₂' = T₂ := RingHom.ext fun _ => rfl
  have hdl' : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁' T₂' c₂ := matrixDistanceLE_of_comp_isometry Hf.subtype hsub T₁' T₂' (by rw [hc1, hc2]; exact hdl)
  have hν : 0 < Real.exp (-δ) := Real.exp_pos _
  have hexp : (Real.exp (-δ))⁻¹ ^ (j * p ^ a) = Real.exp μ := by
    rw [← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]
  have hbW : ∀ T ∈ ({T₁', T₂'} : Set (G.E →+* Hf)), ∀ x : Hf, ∃! zz : (Fin j → Fin (p ^ a)) → Hf,
      x = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * zz I ^ p ^ a ∧
        ∀ I, ‖zz I‖ ^ p ^ a ≤ Real.exp μ * ‖x‖ := by
    intro T hT x
    rcases hT with rfl | hT
    · have := hbas₁ (Real.exp (-δ)) a hν hl₀
      rw [hexp] at this
      exact existsUnique_decomposition_subfield Hf (fun m => T₁ (G.ψ (G.u m))) (fun m => hT₁ _) _ this x
    · rw [Set.mem_singleton_iff] at hT; subst hT
      have := hbas₂f (Real.exp (-δ)) a hν hl₀
      rw [hexp] at this
      exact existsUnique_decomposition_subfield Hf (fun m => T₂ (G.ψ (G.u m))) (fun m => hT₂f _) _ this x
  have hag : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeOnBase G β T₁' T₂' := by
    refine ⟨fun y => ⟨(hpt₁ e₁ T₁ hP₁).2.1 y, (hpt₂ e₂ T₂ hP₂).2.1 y⟩, fun c' => Subtype.ext ?_,
      fun m => Subtype.ext ?_⟩
    · show T₁ _ = T₂ _
      rw [(hpt₁ e₁ T₁ hP₁).2.2.2.1, (hpt₂ e₂ T₂ hP₂).2.2.2.1]; exact R.agree _ (hcP c')
    · show T₁ _ = T₂ _
      rw [(hpt₁ e₁ T₁ hP₁).2.2.2.2.1, (hpt₂ e₂ T₂ hP₂).2.2.2.2.1]
      congr 1; ext I; rw [coeff_map, coeff_map]; exact R.agree _ (Lv.tn_mem m I)
  have hlink : IsAnchorLinked A T₁' T₂' := by
    refine ⟨fun i => ?_, max (max ρ 0) D.ρ', max_lt (max_lt hρ one_pos) D.ρ'_lt, fun c => ?_⟩
    · rw [A.al_s0]; exact hag.2.2 (A.io i)
    · show ‖T₂ (A.al c) - T₁ (A.al c)‖ ≤ _
      exact norm_sub_le_max_of_norm_sub_le_mul _ _ (R.ι₁ (A.al c)) (R.ι₂ (A.al c)) (norm_nonneg _) (A.al_le c)
        ((hpt₁ e₁ T₁ hP₁).2.2.1 _) ((hpt₂ e₂ T₂ hP₂).2.2.1 _) (norm_embRight_sub_embLeft_le_radius D R0 c)
  have hwin := hWin Hf T₁' T₂' μ hag hlink (fun s => Subtype.ext (hb s)) hμ0 hbW c₂ hc₂t hdl'
  have hfin := matrixDistanceLE_comp_isometry Hf.subtype hsub T₁' T₂' hwin
  rw [hc1, hc2] at hfin
  exact ⟨e₁, e₂, T₁, T₂, hP₁, hP₂, hb, hfin⟩

namespace GaussRealizationAmalgamation
open Desingularization.LogResolution.FiberSystems.GaussNorm
variable {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}
  {A : GenericAnchor (p := p) G β} {Kh : Subfield G.E} {D : GaussExtension A Kh} {l : ℝ} {z : D.KbP ⊗[D.EP] D.KbP → ℝ}

lemma norm_apply_eq_of_tmul (R : GaussRealization D l z) (t : D.KbP ⊗[D.EP] D.KbP →+* R.H)
    (ht : ∀ a b, t (a ⊗ₜ b) = R.ι₁ a * R.ι₂ b) (w : D.KbP ⊗[D.EP] D.KbP) : ‖t w‖ = z w := by
  obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq w
  rw [R.real, map_sum]
  simp only [ht]

lemma apply_mem_algClosedSubfield_of_tmul (R : GaussRealization D l z) (t : D.KbP ⊗[D.EP] D.KbP →+* R.H)
    (ht : ∀ a b, t (a ⊗ₜ b) = R.ι₁ a * R.ι₂ b) (w : D.KbP ⊗[D.EP] D.KbP) : t w ∈ R.algClosedSubfield := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact R.algClosedSubfield.zero_mem
  | tmul a b => rw [ht]; exact R.algClosedSubfield.mul_mem (R.mem a).1 (R.mem b).2
  | add a b ha hb => rw [map_add]; exact R.algClosedSubfield.add_mem ha hb

theorem exists_common_isometric_target_of_gaussRealizations (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (R R' : GaussRealization D l z) :
    ∃ (Am : Type u) (_ : NormedField Am) (_ : IsUltrametricDist Am) (_ : CompleteSpace Am)
      (f₁ : R.H →+* Am) (f₂ : R'.H →+* Am), IsIsometric f₁ ∧ IsIsometric f₂ ∧ f₁.comp R.ι₁ = f₂.comp R'.ι₁ ∧
      f₁.comp R.ι₂ = f₂.comp R'.ι₂ ∧ ∀ m, f₁ (R.x m) = f₂ (R'.x m) := by
  obtain ⟨t, ht⟩ := exists_tensorProduct_ringHom_tmul D.EP R.ι₁ R.ι₂ R.agree
  obtain ⟨t', ht'⟩ := exists_tensorProduct_ringHom_tmul D.EP R'.ι₁ R'.ι₂ R'.agree
  have hn : ∀ w, ‖t w‖ = ‖t' w‖ := fun w => by rw [norm_apply_eq_of_tmul R t ht, norm_apply_eq_of_tmul R' t' ht']
  let hR : MvPolynomial (Fin j) (D.KbP ⊗[D.EP] D.KbP) →+* R.H := MvPolynomial.eval₂Hom t R.x
  let hR' : MvPolynomial (Fin j) (D.KbP ⊗[D.EP] D.KbP) →+* R'.H := MvPolynomial.eval₂Hom t' R'.x
  have hle : ∀ F, ‖hR F‖ = ‖hR' F‖ := fun F => le_antisymm
    (norm_eval₂_le_of_isGaussPoint t t' R'.algClosedSubfield hn (apply_mem_algClosedSubfield_of_tmul R' t' ht') R.x R'.x R.gauss.1 R'.gauss F)
    (norm_eval₂_le_of_isGaussPoint t' t R.algClosedSubfield (fun w => (hn w).symm) (apply_mem_algClosedSubfield_of_tmul R t ht) R'.x R.x R'.gauss.1 R.gauss F)
  let v₃ := (NormedField.valuation (K := R.H)).comap hR
  have hv : ∀ F, ‖hR F‖ = v₃ F := fun F => rfl
  obtain ⟨φ, hφ, hφc⟩ := exists_isIsometric_lift v₃ hR hv
  obtain ⟨φ', hφ', hφc'⟩ := exists_isIsometric_lift v₃ hR' (fun F => by rw [← hle]; exact hv F)
  obtain ⟨Am, iA, uA, cA, -, f₁, f₂, hf₁, hf₂, hc⟩ :=
    hAm (normedFractionField v₃) R.H R'.H φ φ' (fun x => ⟨hφ x, hφ' x⟩)
  have key : ∀ F, f₁ (hR F) = f₂ (hR' F) := fun F => by
    have h1 := RingHom.congr_fun hc (toNormedFractionField v₃ F)
    have e1 : φ (toNormedFractionField v₃ F) = hR F := RingHom.congr_fun hφc F
    have e2 : φ' (toNormedFractionField v₃ F) = hR' F := RingHom.congr_fun hφc' F
    simp only [RingHom.comp_apply, e1, e2] at h1
    exact h1
  refine ⟨Am, iA, uA, cA, f₁, f₂, hf₁, hf₂, ?_, ?_, ?_⟩
  · ext a
    have := key (MvPolynomial.C (a ⊗ₜ 1))
    simpa [hR, hR', ht, ht'] using this
  · ext b
    have := key (MvPolynomial.C (1 ⊗ₜ b))
    simpa [hR, hR', ht, ht'] using this
  · intro m
    simpa [hR, hR'] using key (MvPolynomial.X m)

end GaussRealizationAmalgamation

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GaussRealizationAmalgamation in
theorem witnessIndependentOfRealization_of_graphPointsFiniteSeparated {k : Type u} [Field k] {p : ℕ} (hPt : GraphPointsFiniteSeparated k p) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) :
    WitnessIndependentOfRealization k p := by
  intro j P _ _ _ G β hHP Kh γ l L hKh hc hβ hl0 hl hγ0 hγ1 A D z hz
  refine ⟨?_, ?_⟩
  · obtain ⟨H, iH, uH, cH, aH, Om, ι₁, ι₂, x, hac, hcl, hiso, hmem, hag, hreal, hg⟩ :=
      GaussNorm.exists_isGaussPoint_realizing_tensorSpectrum hAmb D.EP j hl0 hz
    exact ⟨{
      H := H
      algClosedSubfield := Om
      isAlgClosed_algClosedSubfield := hac
      isClosed_algClosedSubfield := hcl
      ι₁ := ι₁
      ι₂ := ι₂
      iso := hiso
      mem := hmem
      agree := hag
      real := hreal
      x := x
      gauss := hg }⟩
  · intro m₀ r M b c R R' hW
    obtain ⟨ρ, s₀, -, -, hP⟩ := hPt j P G β hHP Kh γ l L hKh hc hβ hl0 hl hγ0 hγ1
    have hcount : GaussNorm.PointCountBound L l := fun H _ _ _ ι x hι hx => (hP H ι x hι hx).2
    obtain ⟨Am, iA, uA, cA, f₁, f₂, hf₁, hf₂, h1, h2, hx⟩ := exists_common_isometric_target_of_gaussRealizations hAm R R'
    have hxl : ∀ R : GaussRealization D l z, ‖R.x‖ ≤ l := fun R =>
      (pi_norm_le_iff_of_nonneg hl0.le).2 fun m => (R.gauss.1 m).le
    have iso1 : ∀ R : GaussRealization D l z, IsIsometric (R.ι₁.comp D.emb) := fun R a => by
      rw [RingHom.comp_apply, R.iso.1, D.emb_iso]
    have iso2 : ∀ R : GaussRealization D l z, IsIsometric (R.ι₂.comp D.emb) := fun R a => by
      rw [RingHom.comp_apply, R.iso.2, D.emb_iso]
    have h1' : f₁.comp (R.ι₁.comp D.emb) = f₂.comp (R'.ι₁.comp D.emb) := by
      rw [← RingHom.comp_assoc, h1, RingHom.comp_assoc]
    have h2' : f₁.comp (R.ι₂.comp D.emb) = f₂.comp (R'.ι₂.comp D.emb) := by
      rw [← RingHom.comp_assoc, h2, RingHom.comp_assoc]
    obtain ⟨e₁, e₂, T₁, T₂, p₁, p₂, hb, hd⟩ := hW
    obtain ⟨e₁', T₁', q₁, c₁⟩ := GaussNorm.exists_isGraphPoint_of_isIsometric_comp_eq L hl0.le hcount f₁ f₂ hf₁ hf₂ _ _ (iso1 R) (iso1 R')
      h1' R.x R'.x (hxl R) (hxl R') hx p₁
    obtain ⟨e₂', T₂', q₂, c₂⟩ := GaussNorm.exists_isGraphPoint_of_isIsometric_comp_eq L hl0.le hcount f₁ f₂ hf₁ hf₂ _ _ (iso2 R) (iso2 R')
      h2' R.x R'.x (hxl R) (hxl R') hx p₂
    refine ⟨e₁', e₂', T₁', T₂', q₁, q₂, fun s => f₂.injective ?_, ?_⟩
    · have a1 := RingHom.congr_fun c₁ (b s)
      have a2 := RingHom.congr_fun c₂ (b s)
      simp only [RingHom.comp_apply] at a1 a2
      rw [a1, a2, hb s]
    · rw [← GaussNorm.matrixDistanceLE_comp_iff_of_isIsometric M f₂ hf₂, c₁, c₂, GaussNorm.matrixDistanceLE_comp_iff_of_isIsometric M f₁ hf₁]
      exact hd

namespace LimitRealization
open Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints
variable {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}
  {A : GenericAnchor (p := p) G β} {Kh : Subfield G.E} {Dp : GaussExtension A Kh} {l : ℝ}
  {ι : Type u} {U : Ultrafilter ι} {zf : ι → (Dp.KbP ⊗[Dp.EP] Dp.KbP → ℝ)} {Rz : ∀ α, GaussRealization Dp l (zf α)}
  (D : Ultralimit (fun α => (Rz α).H) U)

def limitRealization (hC : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u}) (hl0 : 0 ≤ l) {z : Dp.KbP ⊗[Dp.EP] Dp.KbP → ℝ}
    (hz : Tendsto zf (U : Filter ι) (𝓝 z)) : GaussRealization Dp l z where
  H := D.S
  algClosedSubfield := (D.limitSubfield (fun α => (Rz α).algClosedSubfield)).topologicalClosure
  isAlgClosed_algClosedSubfield := hC D.S (D.limitSubfield _) _ (D.isAlgClosed_limitSubfield _ fun α => (Rz α).isAlgClosed_algClosedSubfield) rfl
  isClosed_algClosedSubfield := Subfield.isClosed_topologicalClosure _
  ι₁ := D.φ.comp (D.piRingHom (fun α => (Rz α).ι₁) (fun α x => ((Rz α).iso.1 x).le))
  ι₂ := D.φ.comp (D.piRingHom (fun α => (Rz α).ι₂) (fun α x => ((Rz α).iso.2 x).le))
  iso := ⟨fun a => D.norm_limitMap_piRingHom _ (fun α x => (Rz α).iso.1 x) a, fun a => D.norm_limitMap_piRingHom _ (fun α x => (Rz α).iso.2 x) a⟩
  mem := fun a => ⟨Subfield.le_topologicalClosure _ (D.mem_limitSubfield.2 ⟨_, fun α => ((Rz α).mem a).1, rfl⟩),
    Subfield.le_topologicalClosure _ (D.mem_limitSubfield.2 ⟨_, fun α => ((Rz α).mem a).2, rfl⟩)⟩
  agree := fun a ha => congrArg D.φ (Subtype.ext (funext fun α => (Rz α).agree a ha))
  real := fun n a b => by
    simp only [RingHom.comp_apply, ← map_mul, ← map_sum]
    symm
    refine D.norm_limitMap_eq_of_tendsto ?_
    have h := tendsto_pi_nhds.1 hz (∑ i, a i ⊗ₜ b i)
    refine h.congr fun α => ?_
    rw [(Rz α).real]
    congr 1
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rfl
  x := fun m => D.φ (D.boundedVector (fun α => (Rz α).x) l (fun α m => ((Rz α).gauss.1 m).le) m)
  gauss := D.isGaussPoint_limit hl0 (fun α m => (Rz α).gauss.1 m) (fun α => (Rz α).gauss)

variable {γ : ℝ} (L : TowerLevel p G β Kh γ)

theorem isWitnessedAt_limitRealization_of_eventually (hC : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u}) (hγ : 0 < γ) (hl0 : 0 ≤ l) (hlγ : l < γ ^ 2)
    {z : Dp.KbP ⊗[Dp.EP] Dp.KbP → ℝ} (hz : Tendsto zf (U : Filter ι) (𝓝 z)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hb₁ : ∀ α e T, L.IsGraphPoint ((Rz α).ι₁.comp Dp.emb) (Rz α).x e T → ‖e‖ ≤ ρ ∧ IsIsometric T)
    (hb₂ : ∀ α e T, L.IsGraphPoint ((Rz α).ι₂.comp Dp.emb) (Rz α).x e T → ‖e‖ ≤ ρ ∧ IsIsometric T)
    (hex₁ : ∀ α, ∃ e T, L.IsGraphPoint ((Rz α).ι₁.comp Dp.emb) (Rz α).x e T)
    (hex₂ : ∀ α, ∃ e T, L.IsGraphPoint ((Rz α).ι₂.comp Dp.emb) (Rz α).x e T)
    {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) {c : ℝ}
    (hev : ∀ᶠ α in (U : Filter ι), WitnessedPoints.IsWitnessedAt L Dp M b (Rz α) c) :
    WitnessedPoints.IsWitnessedAt L Dp M b (limitRealization D hC hl0 hz) c := by
  classical
  have hch : ∀ α, ∃ (e₁ e₂ : Fin j → (Rz α).H) (T₁ T₂ : G.E →+* (Rz α).H),
      L.IsGraphPoint ((Rz α).ι₁.comp Dp.emb) (Rz α).x e₁ T₁ ∧ L.IsGraphPoint ((Rz α).ι₂.comp Dp.emb) (Rz α).x e₂ T₂ ∧
      (WitnessedPoints.IsWitnessedAt L Dp M b (Rz α) c → (∀ s, T₁ (b s) = T₂ (b s)) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c) := fun α => by
    by_cases h : WitnessedPoints.IsWitnessedAt L Dp M b (Rz α) c
    · obtain ⟨e₁, e₂, T₁, T₂, h1, h2, h3, h4⟩ := h
      exact ⟨e₁, e₂, T₁, T₂, h1, h2, fun _ => ⟨h3, h4⟩⟩
    · obtain ⟨e₁, T₁, h1⟩ := hex₁ α
      obtain ⟨e₂, T₂, h2⟩ := hex₂ α
      exact ⟨e₁, e₂, T₁, T₂, h1, h2, fun h' => absurd h' h⟩
  choose e₁ e₂ T₁ T₂ h1 h2 h3 using hch
  have hx : ∀ α m, ‖(Rz α).x m‖ ≤ l := fun α m => ((Rz α).gauss.1 m).le
  have he₁ : ∀ α m, ‖e₁ α m‖ ≤ ρ := fun α => norm_apply_le_of_norm_le (hb₁ α _ _ (h1 α)).1
  have he₂ : ∀ α m, ‖e₂ α m‖ ≤ ρ := fun α => norm_apply_le_of_norm_le (hb₂ α _ _ (h2 α)).1
  have hT₁ : ∀ α x, ‖T₁ α x‖ = ‖x‖ := fun α => (hb₁ α _ _ (h1 α)).2
  have hT₂ : ∀ α x, ‖T₂ α x‖ = ‖x‖ := fun α => (hb₂ α _ _ (h2 α)).2
  have hi₁ : ∀ α x, ‖((Rz α).ι₁.comp Dp.emb) x‖ = ‖x‖ := fun α x => by
    rw [RingHom.comp_apply, (Rz α).iso.1, Dp.emb_iso]
  have hi₂ : ∀ α x, ‖((Rz α).ι₂.comp Dp.emb) x‖ = ‖x‖ := fun α x => by
    rw [RingHom.comp_apply, (Rz α).iso.2, Dp.emb_iso]
  have p1 := D.isGraphPoint_limit L hγ hl0 hlγ (fun α => (Rz α).ι₁.comp Dp.emb) hi₁ (fun α => (Rz α).x) hx
    hρ0 hρ e₁ he₁ T₁ hT₁ h1
  have p2 := D.isGraphPoint_limit L hγ hl0 hlγ (fun α => (Rz α).ι₂.comp Dp.emb) hi₂ (fun α => (Rz α).x) hx
    hρ0 hρ e₂ he₂ T₂ hT₂ h2
  refine ⟨_, _, _, _, p1, p2, fun s => ?_, ?_⟩
  · exact D.limitMap_eq_of_eventually_eq (hev.mono fun α hα => (h3 α hα).1 s)
  · exact D.matrixDistanceLE_limit_of_eventually M T₁ T₂ _ _ (hev.mono fun α hα => (h3 α hα).2)

theorem exists_family_of_isGraphPoint_limitMap (hγ : 0 < γ) (hl0 : 0 ≤ l) (hlγ : l < γ ^ 2) {ρ s₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hs₀ : 0 < s₀) (N : ℕ) (ιf : ∀ α, G.E →+* (Rz α).H) (hι : ∀ α x, ‖ιf α x‖ = ‖x‖)
    (hb : ∀ α e T, L.IsGraphPoint (ιf α) (Rz α).x e T → ‖e‖ ≤ ρ ∧ IsIsometric T ∧
      ∀ e' T', L.IsGraphPoint (ιf α) (Rz α).x e' T' → e ≠ e' → s₀ ≤ ‖e - e'‖)
    (hc : ∀ α, (N : ℕ∞) ≤ {e | ∃ T, L.IsGraphPoint (ιf α) (Rz α).x e T}.encard)
    (hcR : {e | ∃ T, L.IsGraphPoint (D.φ.comp (D.piRingHom ιf fun α x => (hι α x).le)) (fun m => D.φ (D.boundedVector (fun α => (Rz α).x) l (fun α m => ((Rz α).gauss.1 m).le) m)) e T}.encard
      ≤ N)
    (e : Fin j → D.S) (T : G.E →+* D.S)
    (he : L.IsGraphPoint (D.φ.comp (D.piRingHom ιf fun α x => (hι α x).le)) (fun m => D.φ (D.boundedVector (fun α => (Rz α).x) l (fun α m => ((Rz α).gauss.1 m).le) m)) e T) :
    ∃ (ef : ∀ α, Fin j → (Rz α).H) (Tf : ∀ α, G.E →+* (Rz α).H) (hTf : ∀ α x, ‖Tf α x‖ = ‖x‖),
      (∀ α, L.IsGraphPoint (ιf α) (Rz α).x (ef α) (Tf α)) ∧ T = D.φ.comp (D.piRingHom Tf fun α x => (hTf α x).le) := by
  classical
  have hg : ∀ α, ∃ g : Fin N → (Fin j → (Rz α).H), Function.Injective g ∧
      ∀ i, g i ∈ {e | ∃ T, L.IsGraphPoint (ιf α) (Rz α).x e T} := fun α => exists_injective_fin_of_le_encard _ N (hc α)
  choose g hgi hgp using hg
  choose Tg hTg using hgp
  have hgb : ∀ α i m, ‖g α i m‖ ≤ ρ := fun α i => norm_apply_le_of_norm_le (hb α _ _ (hTg α i)).1
  have hTgi : ∀ α i x, ‖Tg α i x‖ = ‖x‖ := fun α i => (hb α _ _ (hTg α i)).2.1
  have hx : ∀ α m, ‖(Rz α).x m‖ ≤ l := fun α m => ((Rz α).gauss.1 m).le
  let eL : Fin N → Fin j → D.S := fun i m => D.φ (D.boundedVector (fun α => g α i) ρ (fun α => hgb α i) m)
  have hpt : ∀ i, L.IsGraphPoint (D.φ.comp (D.piRingHom ιf fun α x => (hι α x).le)) (fun m => D.φ (D.boundedVector (fun α => (Rz α).x) l (fun α m => ((Rz α).gauss.1 m).le) m)) (eL i)
      (D.φ.comp (D.piRingHom (fun α => Tg α i) fun α x => (hTgi α i x).le)) := fun i =>
    D.isGraphPoint_limit L hγ hl0 hlγ ιf hι (fun α => (Rz α).x) hx hρ0 hρ (fun α => g α i) (fun α => hgb α i)
      (fun α => Tg α i) (fun α => hTgi α i) (fun α => hTg α i)
  have hinj : Function.Injective eL := by
    intro i i' heq
    by_contra hne
    have hsep : ∀ α, ∃ m, s₀ ≤ ‖g α i m - g α i' m‖ := fun α => by
      have h := (hb α _ _ (hTg α i)).2.2 _ _ (hTg α i') (fun h => hne (hgi α h))
      by_contra hall
      push Not at hall
      have : ‖g α i - g α i'‖ < s₀ := (pi_norm_lt_iff hs₀).2 hall
      linarith
    obtain ⟨m, hm⟩ := (Ultrafilter.eventually_exists_iff (f := U)).1 (Eventually.of_forall hsep)
    have h1 : s₀ ≤ ‖D.φ (D.boundedVector (fun α => g α i) ρ (fun α => hgb α i) m -
        D.boundedVector (fun α => g α i') ρ (fun α => hgb α i') m)‖ :=
      D.le_norm_limitMap_of_eventually (hm.mono fun α h => by simpa using h)
    rw [map_sub] at h1
    have h2 := congrFun heq m
    simp only [eL] at h2
    rw [h2, sub_self, norm_zero] at h1
    linarith
  have hsub : Set.range eL ⊆ {e | ∃ T, L.IsGraphPoint (D.φ.comp (D.piRingHom ιf fun α x => (hι α x).le))
      (fun m => D.φ (D.boundedVector (fun α => (Rz α).x) l (fun α m => ((Rz α).gauss.1 m).le) m)) e T} := fun _ ⟨i, hi⟩ => ⟨_, hi ▸ hpt i⟩
  have hrange : (Set.range eL).encard = N := by
    rw [← Set.image_univ, hinj.encard_image, Set.encard_univ]; simp
  have heq := (Set.finite_range eL).eq_of_subset_of_encard_le hsub (hcR.trans hrange.ge)
  obtain ⟨i, hi⟩ : e ∈ Set.range eL := heq ▸ ⟨T, he⟩
  refine ⟨fun α => g α i, fun α => Tg α i, fun α => hTgi α i, fun α => hTg α i, ?_⟩
  ext a
  rw [he.2.2 a, (hpt i).2.2 a, hi]

end LimitRealization

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LimitRealization Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints in
theorem witnessSetIsClopenOfGapOfRigid_of_existsUltralimit {k : Type u} [Field k] {p : ℕ} (hP : GraphPointsFiniteSeparated k p) (hW : WitnessIndependentOfRealization k p)
    (hU : ExistsUltralimit.{u}) (hA : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hC : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u}) : WitnessSetIsClopenOfGapOfRigid k p := by
  classical
  intro j P _ _ _ G β hG Kh γ l L hKh hcK hβK hl0 hlγ hγ0 hγ1 A Dp m₀ r M b c₁ c₂ hFr hc12 hRel hgap
  obtain ⟨ε₁, hε₁, hRel⟩ := hRel
  obtain ⟨ρ, s₀, hρ1, hs₀, hPF⟩ := hP j P G β hG Kh γ l L hKh hcK hβK hl0 hlγ hγ0 hγ1
  have hWI := hW j P G β hG Kh γ l L hKh hcK hβK hl0 hlγ hγ0 hγ1 A Dp
  have hxl : ∀ {z} (R : GaussRealization Dp l z), ‖R.x‖ ≤ l := fun R =>
    (pi_norm_le_iff_of_nonneg hl0.le).2 fun m => (R.gauss.1 m).le
  have iso1 : ∀ {z} (R : GaussRealization Dp l z), IsIsometric (R.ι₁.comp Dp.emb) := fun R a => by
    rw [RingHom.comp_apply, R.iso.1, Dp.emb_iso]
  have iso2 : ∀ {z} (R : GaussRealization Dp l z), IsIsometric (R.ι₂.comp Dp.emb) := fun R a => by
    rw [RingHom.comp_apply, R.iso.2, Dp.emb_iso]
  have key := fun {z} (R : GaussRealization Dp l z) (ιR : G.E →+* R.H) (h : IsIsometric ιR) => hPF R.H ιR R.x h (hxl R)
  set ρ' := max ρ 0 with hρ'
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hρ'1 : ρ' < 1 := max_lt hρ1 one_pos
  set N := p ^ L.r
  let X := ↥(tensorSpectrum Dp.EP Dp.KbP Dp.KbP)
  let Rz : ∀ α : X, GaussRealization Dp l α.1 := fun α => Classical.choice (hWI α.1 α.2).1
  have hAiff : ∀ α : X, (α.1 ∈ {z | ∃ R : GaussRealization Dp l z, WitnessedPoints.IsWitnessedAt L Dp M b R c₁}) ↔
      WitnessedPoints.IsWitnessedAt L Dp M b (Rz α) c₁ :=
    fun α => ⟨fun ⟨R, h⟩ => (hWI α.1 α.2).2 m₀ r M b c₁ R (Rz α) h, fun h => ⟨_, h⟩⟩
  have hbd : ∀ {z} (R : GaussRealization Dp l z) (ιR : G.E →+* R.H) (h : IsIsometric ιR) e T, L.IsGraphPoint ιR R.x e T →
      ‖e‖ ≤ ρ' ∧ IsIsometric T ∧ ∀ e' T', L.IsGraphPoint ιR R.x e' T' → e ≠ e' → s₀ ≤ ‖e - e'‖ := fun R ιR h e T hpt => by
    obtain ⟨h1, h2, -, -, -, -, -, h8⟩ := (key R ιR h).1 e T hpt
    exact ⟨h1.trans (le_max_left _ _), h2, h8⟩
  have hcnt : ∀ {z} (R : GaussRealization Dp l z) (ιR : G.E →+* R.H) (h : IsIsometric ιR),
      {e | ∃ T, L.IsGraphPoint ιR R.x e T}.encard = N := fun R ιR h => (key R ιR h).2.2 R.ac
  constructor
  · rw [isClosed_iff_ultrafilter]
    intro z U hUz hAU
    obtain ⟨D⟩ := nonempty_ultralimit hU hA (fun α : X => (Rz α).H) U
    have hz : Tendsto (fun α : X => α.1) (U : Filter X) (𝓝 z.1) :=
      (continuous_subtype_val.tendsto z).mono_left hUz
    obtain ⟨α₀, hα₀⟩ := U.nonempty_of_mem hAU
    obtain ⟨e₀, -, T₀, -, hp₀, -⟩ := (hAiff α₀).1 hα₀
    have hN : (N : ℕ∞) ≠ 0 := by
      rw [← hcnt (Rz α₀) _ (iso1 (Rz α₀)), Set.encard_ne_zero]; exact ⟨e₀, T₀, hp₀⟩
    have hex : ∀ {z} (R : GaussRealization Dp l z) (ιR : G.E →+* R.H) (h : IsIsometric ιR), ∃ e T, L.IsGraphPoint ιR R.x e T :=
      fun R ιR h => by
        have := hcnt R ιR h
        rw [← this, Set.encard_ne_zero] at hN
        obtain ⟨e, T, hT⟩ := hN
        exact ⟨e, T, hT⟩
    have hev : ∀ᶠ α in (U : Filter X), WitnessedPoints.IsWitnessedAt L Dp M b (Rz α) c₁ :=
      Filter.mem_of_superset hAU fun α h => (hAiff α).1 h
    exact ⟨_, isWitnessedAt_limitRealization_of_eventually D L hC hγ0 hl0.le hlγ hz hρ'0 hρ'1
      (fun α e T h => ⟨(hbd (Rz α) _ (iso1 (Rz α)) e T h).1, (hbd (Rz α) _ (iso1 (Rz α)) e T h).2.1⟩)
      (fun α e T h => ⟨(hbd (Rz α) _ (iso2 (Rz α)) e T h).1, (hbd (Rz α) _ (iso2 (Rz α)) e T h).2.1⟩)
      (fun α => hex (Rz α) _ (iso1 (Rz α))) (fun α => hex (Rz α) _ (iso2 (Rz α))) M b hev⟩
  · rw [isOpen_iff_ultrafilter]
    intro z hzA U hUz
    obtain ⟨D⟩ := nonempty_ultralimit hU hA (fun α : X => (Rz α).H) U
    have hz : Tendsto (fun α : X => α.1) (U : Filter X) (𝓝 z.1) :=
      (continuous_subtype_val.tendsto z).mono_left hUz
    obtain ⟨R', hR'⟩ := hzA
    set Rl := limitRealization D hC hl0.le hz with hRl
    have hw := (hWI z.1 z.2).2 m₀ r M b c₁ R' Rl hR'
    obtain ⟨e₁, e₂, T₁, T₂, hp1, hp2, hag, hdl⟩ := hw
    obtain ⟨ef₁, Tf₁, hTf₁, hpf₁, rfl⟩ := exists_family_of_isGraphPoint_limitMap D L hγ0 hl0.le hlγ hρ'0 hρ'1 hs₀ N
      (fun α => (Rz α).ι₁.comp Dp.emb) (fun α => iso1 (Rz α)) (fun α => hbd (Rz α) _ (iso1 (Rz α)))
      (fun α => (hcnt (Rz α) _ (iso1 (Rz α))).ge) (key Rl _ (iso1 Rl)).2.1 e₁ T₁ hp1
    obtain ⟨ef₂, Tf₂, hTf₂, hpf₂, rfl⟩ := exists_family_of_isGraphPoint_limitMap D L hγ0 hl0.le hlγ hρ'0 hρ'1 hs₀ N
      (fun α => (Rz α).ι₂.comp Dp.emb) (fun α => iso2 (Rz α)) (fun α => hbd (Rz α) _ (iso2 (Rz α)))
      (fun α => (hcnt (Rz α) _ (iso2 (Rz α))).ge) (key Rl _ (iso2 Rl)).2.1 e₂ T₂ hp2
    have hD := D.eventually_matrixDistanceLE_of_lt M Tf₁ Tf₂ _ _ hdl hc12
    have hA' : ∀ s, ∀ᶠ α in (U : Filter X), ‖Tf₁ α (b s) - Tf₂ α (b s)‖ < ε₁ := fun s => by
      have h0 : ‖D.φ (D.piRingHom Tf₁ (fun α x => (hTf₁ α x).le) (b s) - D.piRingHom Tf₂ (fun α x => (hTf₂ α x).le) (b s))‖
          < ε₁ := by
        have hs : D.φ (D.piRingHom Tf₁ (fun α x => (hTf₁ α x).le) (b s)) =
            D.φ (D.piRingHom Tf₂ (fun α x => (hTf₂ α x).le) (b s)) := hag s
        rw [map_sub, hs, sub_self, norm_zero]; exact hε₁
      filter_upwards [D.eventually_norm_lt_of_norm_limitMap_lt h0] with α hα
      exact hα
    filter_upwards [hD, Filter.eventually_all.2 hA'] with α h1 h2
    obtain ⟨-, k1, k1d, k1c, k1b, -⟩ := (key (Rz α) _ (iso1 (Rz α))).1 (ef₁ α) (Tf₁ α) (hpf₁ α)
    obtain ⟨-, k2, k2d, k2c, k2b, -⟩ := (key (Rz α) _ (iso2 (Rz α))).1 (ef₂ α) (Tf₂ α) (hpf₂ α)
    have hagr : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeOnBase G β (Tf₁ α) (Tf₂ α) := by
      refine ⟨fun y => ⟨k1 y, k2 y⟩, fun c' => ?_, fun m => ?_⟩
      · rw [k1c, k2c]; exact (Rz α).agree _ (emb_mem_extendedField Dp (hcK c'))
      · rw [k1b, k2b]
        congr 1
        ext I
        rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
        exact (Rz α).agree _ (emb_mem_extendedField Dp (L.tn_mem m I))
    have hlink : IsAnchorLinked A (Tf₁ α) (Tf₂ α) := by
      refine ⟨fun i => ?_, max (max ρ 0) Dp.ρ', max_lt (max_lt hρ1 one_pos) Dp.ρ'_lt, fun c => ?_⟩
      · rw [A.al_s0]; exact hagr.2.2 (A.io i)
      · exact norm_sub_le_max_of_norm_sub_le_mul _ _ ((Rz α).ι₁ (Dp.emb (A.al c))) ((Rz α).ι₂ (Dp.emb (A.al c))) (norm_nonneg _)
          (A.al_le c) (k1d _) (k2d _) (norm_embRight_sub_embLeft_le_radius Dp (Rz α) c)
    have heq := hRel (Rz α).H (Tf₁ α) (Tf₂ α) hagr hlink h1 (fun s => (h2 s).le)
    exact (hAiff α).2 (hgap _ _ ⟨ef₁ α, ef₂ α, Tf₁ α, Tf₂ α, hpf₁ α, hpf₂ α, heq, h1⟩)

theorem witnessIndependentOfRealization {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : WitnessIndependentOfRealization k p :=
  witnessIndependentOfRealization_of_graphPointsFiniteSeparated graphPointsFiniteSeparated amalgamationProperty existsIsometricCompleteAlgClosed

theorem witnessSetIsClopenOfGapOfRigid {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : WitnessSetIsClopenOfGapOfRigid k p :=
  witnessSetIsClopenOfGapOfRigid_of_existsUltralimit graphPointsFiniteSeparated witnessIndependentOfRealization existsUltralimit existsIsometricCompleteAlgClosed isAlgClosedClosure

theorem existsUniformWitnessGap_of_almostOrthonormalPBasis {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hD : AlmostOrthonormalPBasisOverGaussPoint k p) :
    ExistsUniformWitnessGap k p :=
  existsUniformWitnessGap_of_graphPointsFiniteSeparated graphPointsFiniteSeparated hD

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
