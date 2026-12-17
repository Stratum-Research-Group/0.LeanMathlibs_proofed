import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
import Desingularization.LogResolution.IsometricExtensions.FiberFiniteOfSeparated
open scoped TensorProduct
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ThickLocalUniformization

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement

section
variable (k : Type u) [Field k] (p : ℕ)

def ExistsExtensionOfMargin : Prop := Desingularization.NonarchimedeanAnalysis.Polydisc.ForallHomogeneousPolydisc k p fun {_ _ _ _} G β =>
  ∀ (A : GenericAnchor (p := p) G β) (Kh : Subfield G.E) (ρ' : ℝ), 0 < ρ' → ρ' < 1 → ∃ D : GaussExtension A Kh, D.ρ' = ρ'

def InfiniteFiberPartners : Prop := Desingularization.NonarchimedeanAnalysis.Polydisc.ForallHomogeneousPolydisc k p fun {j P _ _} G β =>
  (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Infinite →
  ∀ Kh : Subfield G.E, IsClosed (Kh : Set G.E) → (∀ c : P, G.ψ (algebraMap P G.O c) ∈ Kh) →
    (∀ m, G.ψ (β m) ∈ Kh) →
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (d : ℝ),
      d < 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d T₁ T₂ → ∀ a ∈ Kh, T₁ a = T₂ a) →
  ∀ (A : GenericAnchor (p := p) G β) (D : GaussExtension A Kh) (ρ'' : ℝ) (s : Finset D.KbP), ρ'' < D.ρ' →
    (∀ a ∈ s, IsSeparable D.EP a) →
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (i₁ i₂ : D.KbP →+* H),
      (∀ x, ‖i₁ x‖ = ‖x‖) → (∀ x, ‖i₂ x‖ = ‖x‖) → (∀ x ∈ D.EP, i₁ x = i₂ x) → (∀ a ∈ s, i₁ a = i₂ a) →
      ∀ b, ‖i₁ (D.emb (A.al (A.ss b))) - i₂ (D.emb (A.al (A.ss b)))‖ ≤ ρ'') →
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : CompleteSpace Q) (ξ : G.E →+* Q)
      (S : Set (D.KbP →+* Q)), (∀ x, ‖ξ x‖ = ‖x‖) ∧ ((fun T : D.KbP →+* Q => T.comp D.emb) '' S).Infinite ∧
      (∀ T ∈ S, (∀ x, ‖T x‖ = ‖x‖) ∧ ∃ d : ℝ, d < 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d ξ (T.comp D.emb)) ∧
      ∀ T ∈ S, ∀ T' ∈ S, ∀ x ∈ D.EP, T x = T' x

end

section
variable {k : Type u} [Field k] {p : ℕ} {j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}
  {β : Fin j → G.O} {A : GenericAnchor (p := p) G β} {Kh : Subfield G.E}

lemma gaussRealization_apply_tmul_sub_tmul {D : GaussExtension A Kh} {l : ℝ} {z : D.KbP ⊗[D.EP] D.KbP → ℝ} (R : GaussRealization D l z) (a : D.KbP) :
    z (a ⊗ₜ 1 + (-1) ⊗ₜ a) = ‖R.ι₁ a - R.ι₂ a‖ := by
  have h := R.real 2 ![a, -1] ![1, a]
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg,
    mul_one, neg_one_mul] at h
  rw [h, sub_eq_add_neg]

lemma emb_mem_extendedField (D : GaussExtension A Kh) {a : G.E} (ha : a ∈ Kh) : D.emb a ∈ D.EP := by
  have : D.emb a ∈ (D.EP : Set D.KbP) := by
    rw [D.EP_eq]; exact subset_closure (Subfield.subset_closure (Or.inl ⟨a, ha, rfl⟩))
  exact this

lemma isClosed_extendedField (D : GaussExtension A Kh) : IsClosed (D.EP : Set D.KbP) := by
  rw [D.EP_eq]; exact isClosed_closure

lemma matrixDistanceLE_mono {m₀ : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E} {H : Type u} [NormedField H] {T₁ T₂ : G.E →+* H}
    {c c' : ℝ} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c) (hc : c ≤ c') : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c' :=
  ⟨h.1.trans hc, fun a b => ⟨(h.2 a b).1.trans hc, (h.2 a b).2.trans hc⟩⟩

end

section
variable {k : Type u} [Field k] {p : ℕ} {j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}
  {β : Fin j → G.O} {A : GenericAnchor (p := p) G β} {Kh : Subfield G.E}

lemma exists_mem_norm_sub_of_isometric_pair {D : GaussExtension A Kh} (U : Set (D.KbP ⊗[D.EP] D.KbP → ℝ)) (s : Finset D.KbP)
    (hs : ∀ x ∈ tensorSpectrum D.EP D.KbP D.KbP, (∀ a ∈ s, x (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0) → x ∈ U)
    {H : Type u} [NormedField H] [IsUltrametricDist H] (i₁ i₂ : D.KbP →+* H)
    (h1 : ∀ x, ‖i₁ x‖ = ‖x‖) (h2 : ∀ x, ‖i₂ x‖ = ‖x‖) (hE : ∀ x ∈ D.EP, i₁ x = i₂ x)
    (hs' : ∀ a ∈ s, i₁ a = i₂ a) :
    ∃ z ∈ U, ∀ a, z (a ⊗ₜ 1 + (-1) ⊗ₜ a) = ‖i₁ a - i₂ a‖ := by
  let _ : Algebra D.EP H := (i₁.comp D.EP.subtype).toAlgebra
  let f₁ : D.KbP →ₐ[D.EP] H := { i₁ with commutes' := fun r => rfl }
  let f₂ : D.KbP →ₐ[D.EP] H := { i₂ with commutes' := fun r => (hE r r.2).symm }
  have hpm : ∀ a b : D.KbP, Algebra.TensorProduct.productMap f₁ f₂ (a ⊗ₜ b) = i₁ a * i₂ b :=
    fun a b => Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
  refine ⟨fun w => ‖Algebra.TensorProduct.productMap f₁ f₂ w‖, hs _ ⟨?_, ?_, ?_⟩ ?_, ?_⟩
  · intro a b; simp only [map_mul, norm_mul]
  · intro a b; simp only [map_add]; exact IsUltrametricDist.norm_add_le_max _ _
  · intro a b; simp only [hpm, norm_mul, h1, h2]
  · intro a ha; simp only [map_sub, hpm, map_one, mul_one, one_mul, hs' a ha, sub_self, norm_zero]
  · intro a; simp only [map_add, hpm, map_one, map_neg, mul_one, neg_one_mul, sub_eq_add_neg]

end

lemma exists_pair_eqOn_ne_of_infinite {E N Q : Type u} [Field E] [Field N] [Field Q] (emb : E →+* N) (C : Subfield N)
    (K : Subfield E) [FiniteDimensional K E] (s : Finset N) (hs : ∀ a ∈ s, IsIntegral C a)
    (S : Set (N →+* Q)) (hS : ((fun T : N →+* Q => T.comp emb) '' S).Infinite)
    (hC : ∀ T ∈ S, ∀ T' ∈ S, ∀ x ∈ C, T x = T' x) :
    ∃ T ∈ S, ∃ T' ∈ S, (∀ a ∈ s, T a = T' a) ∧ ∃ x ∈ K, T (emb x) ≠ T' (emb x) := by
  obtain ⟨_, ⟨T₀, hT₀, rfl⟩⟩ := hS.nonempty
  by_contra hne
  push Not at hne
  apply hS
  let Φ : (N →+* Q) → (s → Q) := fun T a => T a
  have hV : (Φ '' S).Finite := by
    refine (Set.Finite.pi (t := fun a : s => {v | ∃ T : N →+* Q, (∀ x ∈ C, T x = T₀ x) ∧ T a = v})
      fun a => finite_setOf_apply_of_isIntegral C a (hs a a.2) T₀).subset ?_
    rintro _ ⟨T, hT, rfl⟩ a _
    exact ⟨T, hC T hT T₀ hT₀, rfl⟩
  have hsub : (fun T : N →+* Q => T.comp emb) '' S ⊆
      ⋃ v ∈ Φ '' S, (fun T : N →+* Q => T.comp emb) '' (S ∩ Φ ⁻¹' {v}) := by
    rintro _ ⟨T, hT, rfl⟩
    exact Set.mem_biUnion ⟨T, hT, rfl⟩ ⟨T, ⟨hT, rfl⟩, rfl⟩
  refine (hV.biUnion fun v hv => ?_).subset hsub
  obtain ⟨T₁, hT₁, rfl⟩ := hv
  refine (finite_setOf_eq_on_subfield K (T₁.comp emb)).subset ?_
  rintro _ ⟨T, ⟨hT, hTv⟩, rfl⟩ x hx
  have hTv' : Φ T = Φ T₁ := hTv
  exact hne T hT T₁ hT₁ (fun a ha => congrFun hTv' ⟨a, ha⟩) x hx

theorem norm_embLeft_sub_embRight_substMap_le {k : Type u} [Field k] {p : ℕ} (hPt : GraphPointsFiniteSeparated.{u} k p) {j : ℕ} {P : Type u}
    [NormedField P] [IsUltrametricDist P] [Algebra k P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O} (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β)
    {Kh : Subfield G.E} {γ l : ℝ} (L : TowerLevel p G β Kh γ) (hKcl : IsClosed (Kh : Set G.E))
    (hKP : ∀ c : P, G.ψ (algebraMap P G.O c) ∈ Kh) (hKβ : ∀ m, G.ψ (β m) ∈ Kh)
    (hl0 : 0 < l) (hlγ : l < γ ^ 2) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {A : GenericAnchor (p := p) G β} {D : GaussExtension A Kh}
    {m₀ r : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E} {b : Fin r → G.E} {c c₁ : ℝ}
    (hS : Desingularization.NonarchimedeanAnalysis.Polydisc.SeparatesPartners G β M b c) (hc1 : c₁ ≤ c)
    {z : D.KbP ⊗[D.EP] D.KbP → ℝ} (R : GaussRealization D l z) (hW : WitnessedPoints.IsWitnessedAt L D M b R c₁) {d : ℝ} (hd : d < 1)
    (hdist : ∀ a, ‖R.ι₁ (D.emb a) - R.ι₂ (D.emb a)‖ ≤ d * ‖a‖) :
    ∀ y, ‖R.ι₁ (D.emb (L.σ y)) - R.ι₂ (D.emb (L.σ y))‖ ≤ l / γ * ‖y‖ := by
  obtain ⟨ρ, s₀, hρ1, -, hP⟩ := hPt j P G β hH Kh γ l L hKcl hKP hKβ hl0 hlγ hγ0 hγ1
  have hx : ‖R.x‖ ≤ l := (pi_norm_le_iff_of_nonneg hl0.le).2 fun m => (R.gauss.1 m).le
  have hi1 : IsIsometric (R.ι₁.comp D.emb) := fun x => by
    simp only [RingHom.comp_apply]; rw [R.iso.1, D.emb_iso]
  have hi2 : IsIsometric (R.ι₂.comp D.emb) := fun x => by
    simp only [RingHom.comp_apply]; rw [R.iso.2, D.emb_iso]
  obtain ⟨e₁, e₂, T₁, T₂, hP1, hP2, hb, hDl⟩ := hW
  obtain ⟨-, h1iso, h1c, h1P, h1β, -, h1σ, -⟩ := (hP R.H _ R.x hi1 hx).1 e₁ T₁ hP1
  obtain ⟨-, h2iso, h2c, h2P, h2β, -, h2σ, -⟩ := (hP R.H _ R.x hi2 hx).1 e₂ T₂ hP2
  have hag : ∀ a ∈ Kh, R.ι₁ (D.emb a) = R.ι₂ (D.emb a) := fun a ha => R.agree _ (emb_mem_extendedField D ha)
  have hmap : ∀ m, map (R.ι₁.comp D.emb) (L.tn m) = map (R.ι₂.comp D.emb) (L.tn m) := fun m => by
    ext I; rw [coeff_map, coeff_map]; exact hag _ (L.tn_mem m I)
  have hpart : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β (max ρ d) T₁ T₂ := by
    refine ⟨⟨fun x => ⟨h1iso x, h2iso x⟩, fun c => ?_, fun m => ?_⟩, fun x => ?_⟩
    · rw [h1P, h2P]; exact hag _ (hKP c)
    · rw [h1β, h2β, hmap]
    · have e : T₂ x - T₁ x = (T₂ x - R.ι₂ (D.emb x)) + (R.ι₂ (D.emb x) - R.ι₁ (D.emb x)) +
          (R.ι₁ (D.emb x) - T₁ x) := by ring
      have hx0 := norm_nonneg x
      rw [e]
      refine norm_add_add_le ((h2c x).trans ?_) ?_ ?_
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
      · rw [norm_sub_rev]
        exact (hdist x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)
      · rw [norm_sub_rev]
        exact (h1c x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0)
  have hT : T₁ = T₂ := hS R.H T₁ T₂ (max ρ d) (max_lt hρ1 hd) hpart hb (matrixDistanceLE_mono hDl hc1)
  intro y
  have e : R.ι₁ (D.emb (L.σ y)) - R.ι₂ (D.emb (L.σ y)) =
      (R.ι₁ (D.emb (L.σ y)) - T₁ (L.σ y)) + (T₂ (L.σ y) - R.ι₂ (D.emb (L.σ y))) + 0 := by rw [hT]; ring
  rw [e]
  refine norm_add_add_le ?_ (h2σ y) (by rw [norm_zero]; positivity)
  rw [norm_sub_rev]; exact h1σ y

theorem isFiniteFiberOfSeparated_of_infiniteFiberPartners {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTO : FiberFiniteOrTowerLevels.{u} k p) (hPt : GraphPointsFiniteSeparated.{u} k p) (hN : UltrametricInverseFunction.{u}) (hUU : RingHomUniqueAndDisplaced.{u} p)
    (hCF : LinearCompactness.ClopenNbhdDiagonalFinite.{u} p) (hFC : ExistsUniformWitnessGap.{u} k p) (hFCl : WitnessSetIsClopenOfGapOfRigid.{u} k p)
    (hWI : WitnessIndependentOfRealization.{u} k p) (hPEx : ExistsExtensionOfMargin.{u} k p) (hEnd : InfiniteFiberPartners.{u} k p) : IsFiniteFiberOfSeparated.{u} k p := by
  intro j P _ _ _ G β hH A m₀ r M b c hF hW hRel hExc hc hS
  rcases hTO j P G β hH with hfin | ⟨Kh, hKcl, hKP, hKβ, hKpart, hLev⟩
  · exact hfin
  by_contra hinf
  obtain ⟨cR, εR, hcR, hεR, hRG⟩ := hRel
  set ρp : ℝ := max A.ρ 0 with hρp
  have hρp0 : 0 ≤ ρp := le_max_right _ _
  have hρp1 : ρp < 1 := max_lt A.ρ_lt one_pos
  set B : ℝ := 2 / (1 + ρp) with hB
  have hB1 : 1 < B := by rw [hB, lt_div_iff₀ (by linarith)]; linarith
  have hρB : ρp * B < 1 := by rw [hB, mul_div_assoc', div_lt_one (by linarith)]; linarith
  set c' : ℝ := min c (min cR B) with hc'
  have hc'1 : 1 < c' := lt_min hc (lt_min hcR hB1)
  have hS' : Desingularization.NonarchimedeanAnalysis.Polydisc.SeparatesPartners G β M b c' := fun H _ _ _ T₁ T₂ d hd hp hb hDl =>
    hS H T₁ T₂ d hd hp hb (matrixDistanceLE_mono hDl (min_le_left _ _))
  obtain ⟨c₁, c₂, l₀, h1c₁, hc12, hc2c, hl₀, hgap⟩ :=
    hFC j P G β hH A m₀ r M b c' hF hW ⟨cR, εR, hcR, hεR, hRG⟩ hc'1 hS'
  have hc2R : c₂ ≤ cR := hc2c.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc2B : c₂ ≤ B := hc2c.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc1c : c₁ ≤ c := hc12.le.trans (hc2c.trans (min_le_left _ _))
  set l : ℝ := (max l₀ 0 + 1) / 2 with hl
  have hm1 := le_max_left l₀ 0
  have hm2 := le_max_right l₀ 0
  have hm3 := max_lt hl₀ zero_lt_one
  have hl0 : 0 < l := by rw [hl]; linarith
  have hll₀ : l₀ < l := by rw [hl]; linarith
  have hl1 : l < 1 := by rw [hl]; linarith
  set γ : ℝ := Real.sqrt ((l + 1) / 2) with hγ
  have hγsq : γ ^ 2 = (l + 1) / 2 := Real.sq_sqrt (by linarith)
  have hlγ : l < γ ^ 2 := by rw [hγsq]; linarith
  have hγ0 : 0 < γ := Real.sqrt_pos.2 (by linarith)
  have hγ1 : γ < 1 := by rw [hγ, Real.sqrt_lt' one_pos]; linarith
  obtain ⟨L⟩ := hLev γ hγ0 hγ1
  obtain ⟨ρG, s₀, hρG1, -, hP⟩ := hPt j P G β hH Kh γ l L hKcl hKP hKβ hl0 hlγ hγ0 hγ1
  set ρ'' : ℝ := max (ρp * c₂) (max ρG 0) with hρ''
  have hρ''0 : 0 ≤ ρ'' := (le_max_right _ _).trans (le_max_right _ _)
  have hρ''1 : ρ'' < 1 :=
    max_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc2B hρp0) hρB) (max_lt hρG1 one_pos)
  set ρ' : ℝ := (ρ'' + 1) / 2 with hρ'
  obtain ⟨D, hDρ⟩ := hPEx j P G β hH A Kh ρ' (by rw [hρ']; linarith) (by rw [hρ']; linarith)
  have hcl := hFCl j P G β hH Kh γ l L hKcl hKP hKβ hl0 hlγ hγ0 hγ1 A D m₀ r M b c₁ c₂ hF hc12
    ⟨εR, hεR, fun H _ _ _ T₁ T₂ hAg hLk hDl hε => hRG H T₁ T₂ hAg hLk (matrixDistanceLE_mono hDl hc2R) hε⟩
    (fun z R hw => hgap Kh γ l L D hKcl hKP hKβ hll₀ hl0 hlγ hγ0 hγ1 z R hw)
  have : CompleteSpace D.EP := (isClosed_extendedField D).completeSpace_coe
  have : CharP G.E p := charP_field (k := k) G
  have : CharP D.KbP p := charP_of_injective_ringHom D.emb.injective p
  have : CharP D.EP p := RingHom.charP D.EP.subtype Subtype.val_injective p
  have honto : ∀ r : ℝ, 0 ≤ r → ∃ c : D.EP, ‖c‖ = r := fun r hr => by
    obtain ⟨a, ha⟩ := hH.big.onto r hr
    exact ⟨⟨D.emb (G.ψ (algebraMap P G.O a)), emb_mem_extendedField D (hKP a)⟩, by
      rw [← ha]; show ‖D.emb _‖ = _; rw [D.emb_iso]; exact norm_embedding_algebraMap G a⟩
  have hx : ∀ (z : D.KbP ⊗[D.EP] D.KbP → ℝ) (R : GaussRealization D l z), ‖R.x‖ ≤ l := fun z R =>
    (pi_norm_le_iff_of_nonneg hl0.le).2 fun m => (R.gauss.1 m).le
  have hiso1 : ∀ (z : D.KbP ⊗[D.EP] D.KbP → ℝ) (R : GaussRealization D l z), IsIsometric (R.ι₁.comp D.emb) :=
    fun z R x => by simp only [RingHom.comp_apply]; rw [R.iso.1, D.emb_iso]
  have hiso2 : ∀ (z : D.KbP ⊗[D.EP] D.KbP → ℝ) (R : GaussRealization D l z), IsIsometric (R.ι₂.comp D.emb) :=
    fun z R x => by simp only [RingHom.comp_apply]; rw [R.iso.2, D.emb_iso]
  have hdiag : (fun w => ‖Algebra.TensorProduct.lmul' D.EP w‖) ∈
      {z | ∃ R : GaussRealization D l z, WitnessedPoints.IsWitnessedAt L D M b R c₁} := by
    have hz₀ : (fun w => ‖Algebra.TensorProduct.lmul' D.EP w‖) ∈ tensorSpectrum D.EP D.KbP D.KbP := by
      refine ⟨fun a b => by simp only [map_mul, norm_mul], fun a b => ?_, fun a b => ?_⟩
      · simp only [map_add]; exact IsUltrametricDist.norm_add_le_max _ _
      · simp only [Algebra.TensorProduct.lmul'_apply_tmul, norm_mul]
    obtain ⟨⟨R⟩, -⟩ := hWI j P G β hH Kh γ l L hKcl hKP hKβ hl0 hlγ hγ0 hγ1 A D _ hz₀
    have h12 : R.ι₁ = R.ι₂ := by
      ext a
      have h := gaussRealization_apply_tmul_sub_tmul R a
      rw [← sub_eq_zero, ← norm_eq_zero, ← h]
      simp [Algebra.TensorProduct.lmul'_apply_tmul]
    have hcard := (hP R.H (R.ι₁.comp D.emb) R.x (hiso1 _ R) (hx _ R)).2.2 inferInstance
    obtain ⟨e, T, he⟩ : ∃ e T, L.IsGraphPoint (R.ι₁.comp D.emb) R.x e T := by
      by_contra hno
      push Not at hno
      have h0 : {e | ∃ T, L.IsGraphPoint (R.ι₁.comp D.emb) R.x e T} = ∅ := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun ⟨T, hT⟩ => hno e T hT
      rw [h0, Set.encard_empty] at hcard
      have hne : (p ^ L.r : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      exact hne (by exact_mod_cast hcard.symm)
    have he' : L.IsGraphPoint (R.ι₂.comp D.emb) R.x e T := by rw [← h12]; exact he
    exact ⟨R, e, e, T, T, he, he', fun _ => rfl, matrixDistanceLE_self M T h1c₁⟩
  obtain ⟨s, hsep, hs⟩ := @hCF D.EP D.KbP _ _ _ _ _ _ (normedAlgebraSubfield D.EP) _
    {z | ∃ R : GaussRealization D l z, WitnessedPoints.IsWitnessedAt L D M b R c₁} honto hcl hdiag
  have hpair : ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] (i₁ i₂ : D.KbP →+* H),
      (∀ x, ‖i₁ x‖ = ‖x‖) → (∀ x, ‖i₂ x‖ = ‖x‖) → (∀ x ∈ D.EP, i₁ x = i₂ x) → (∀ a ∈ s, i₁ a = i₂ a) →
      ∃ (z : D.KbP ⊗[D.EP] D.KbP → ℝ) (R : GaussRealization D l z), WitnessedPoints.IsWitnessedAt L D M b R c₁ ∧
        ∀ a, ‖R.ι₁ a - R.ι₂ a‖ = ‖i₁ a - i₂ a‖ := by
    intro H _ _ i₁ i₂ h1 h2 hE hs'
    obtain ⟨z, ⟨R, hWR⟩, hz⟩ := exists_mem_norm_sub_of_isometric_pair _ s hs i₁ i₂ h1 h2 hE hs'
    exact ⟨z, R, hWR, fun a => by rw [← gaussRealization_apply_tmul_sub_tmul R a, hz]⟩
  have hHyp : ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (i₁ i₂ : D.KbP →+* H),
      (∀ x, ‖i₁ x‖ = ‖x‖) → (∀ x, ‖i₂ x‖ = ‖x‖) → (∀ x ∈ D.EP, i₁ x = i₂ x) → (∀ a ∈ s, i₁ a = i₂ a) →
      ∀ b', ‖i₁ (D.emb (A.al (A.ss b'))) - i₂ (D.emb (A.al (A.ss b')))‖ ≤ ρ'' := by
    intro H _ _ _ i₁ i₂ h1 h2 hE hs' b'
    obtain ⟨z, R, ⟨e₁, e₂, T₁, T₂, hP1, hP2, hb, hDl⟩, hR⟩ := hpair H i₁ i₂ h1 h2 hE hs'
    rw [← hR]
    obtain ⟨-, h1iso, h1c, h1P, h1β, -, -, -⟩ := (hP R.H _ R.x (hiso1 z R) (hx z R)).1 e₁ T₁ hP1
    obtain ⟨-, h2iso, h2c, h2P, h2β, -, -, -⟩ := (hP R.H _ R.x (hiso2 z R) (hx z R)).1 e₂ T₂ hP2
    have hag : ∀ a ∈ Kh, R.ι₁ (D.emb a) = R.ι₂ (D.emb a) := fun a ha => R.agree _ (emb_mem_extendedField D ha)
    have hmap : ∀ m, map (R.ι₁.comp D.emb) (L.tn m) = map (R.ι₂.comp D.emb) (L.tn m) := fun m => by
      ext I; rw [coeff_map, coeff_map]; exact hag _ (L.tn_mem m I)
    have hAg : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeOnBase G β T₁ T₂ :=
      ⟨fun x => ⟨h1iso x, h2iso x⟩, fun c => by rw [h1P, h2P]; exact hag _ (hKP c),
        fun m => by rw [h1β, h2β, hmap]⟩
    have hEx := hExc R.H T₁ T₂ c₁ hAg hb hDl b'
    have hσ : ‖A.al (A.ss b')‖ ≤ 1 := A.al_le _
    have hG : ∀ (T ι : G.E →+* R.H), (∀ a, ‖T a - ι a‖ ≤ ρG * ‖a‖) →
        ‖T (A.al (A.ss b')) - ι (A.al (A.ss b'))‖ ≤ ρ'' := fun T ι h =>
      (h _).trans ((mul_le_mul_of_nonneg_right (le_max_left ρG 0) (norm_nonneg _)).trans
        ((mul_le_of_le_one_right (le_max_right _ _) hσ).trans (le_max_right _ _)))
    have hmid : ‖T₁ (A.al (A.ss b')) - T₂ (A.al (A.ss b'))‖ ≤ ρ'' :=
      hEx.trans (((mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans
        (mul_le_mul_of_nonneg_left hc12.le hρp0)).trans (le_max_left _ _))
    have e : R.ι₁ (D.emb (A.al (A.ss b'))) - R.ι₂ (D.emb (A.al (A.ss b'))) =
        (R.ι₁ (D.emb (A.al (A.ss b'))) - T₁ (A.al (A.ss b'))) + (T₁ (A.al (A.ss b')) - T₂ (A.al (A.ss b'))) +
          (T₂ (A.al (A.ss b')) - R.ι₂ (D.emb (A.al (A.ss b')))) := by ring
    rw [e]
    refine norm_add_add_le ?_ hmid (hG _ _ h2c)
    rw [norm_sub_rev]; exact hG _ _ h1c
  obtain ⟨Q, _, _, _, ξ, S, hξ, hSinf, hSprop, hSEP⟩ := hEnd j P G β hH hinf Kh hKcl hKP hKβ hKpart A D ρ''
    s (by rw [hDρ, hρ']; linarith) (fun a ha => hsep a ha) hHyp
  have hpos : 0 < Module.finrank L.σ.fieldRange G.E := by
    rw [L.deg]; exact pow_pos (Fact.out : p.Prime).pos _
  have : FiniteDimensional L.σ.fieldRange G.E := Module.finite_of_finrank_pos hpos
  obtain ⟨T, hT, T', hT', hsTT, x, hx', hne⟩ := exists_pair_eqOn_ne_of_infinite D.emb D.EP L.σ.fieldRange s
    (fun a ha => (hsep a ha).isIntegral) S hSinf hSEP
  obtain ⟨hTi, dT, hdT, hpT⟩ := hSprop T hT
  obtain ⟨hT'i, dT', hdT', hpT'⟩ := hSprop T' hT'
  obtain ⟨z, R, hWR, hR⟩ := hpair Q T T' hTi hT'i (hSEP T hT T' hT') hsTT
  have hdist : ∀ a, ‖R.ι₁ (D.emb a) - R.ι₂ (D.emb a)‖ ≤ max dT dT' * ‖a‖ := fun a => by
    rw [hR]
    have e : T (D.emb a) - T' (D.emb a) = (T (D.emb a) - ξ a) - (T' (D.emb a) - ξ a) := by ring
    rw [e]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact (hpT.2 a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (hpT'.2 a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hclose := norm_embLeft_sub_embRight_substMap_le hPt hH L hKcl hKP hKβ hl0 hlγ hγ0 hγ1 hS hc1c R hWR (max_lt hdT hdT') hdist
  have hclose' : ∀ y, ‖(T.comp D.emb) (L.σ y) - (T'.comp D.emb) (L.σ y)‖ ≤ l / γ * ‖y‖ := fun y => by
    simp only [RingHom.comp_apply]; rw [← hR]; exact hclose y
  have hTiso : IsIsometric (T.comp D.emb) := fun y => by simp only [RingHom.comp_apply]; rw [hTi, D.emb_iso]
  have heq := apply_substMap_eq_of_dist_le (k := k) hUU hN L hl0 hlγ hγ0 hγ1 (T.comp D.emb) (T'.comp D.emb) hTiso
    (fun a ha => hSEP T hT T' hT' _ (emb_mem_extendedField D ha)) hclose'
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx'
  exact hne (heq y)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
