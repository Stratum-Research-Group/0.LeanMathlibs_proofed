import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.AmbientFieldLargeResidue
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallInvariance
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MonomialDenominators
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
open scoped NNReal
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
section
variable {k K' : Type u} [Field k] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] {η' : SeminormPoint k K'} {P' : K' →ₐ[k] Ω} {L' : IntermediateField (PrimeField Ω) Ω} {C0 : LogRegularLocalRing η'} {C' : ValuationChart (normValuation Ω) L'}

theorem coeff_rescaleFamily (w : K') (F : K' → MvPowerSeries Unit K') (f : K') (d : Unit →₀ ℕ) :
    coeff d (rescaleFamily (fun _ => w) F f) = w ^ d () * coeff (Finsupp.single () (d ())) (F f) := by
  unfold rescaleFamily
  rw [coeff_rescale]
  conv_lhs => rw [Finsupp.unique_single d]
  rw [Finsupp.prod_single_index (by simp)]

theorem apply_mem_centerRing_iff_mem_localRing (hRel : IsImageChart P' C0 C') (f : K') : P' f ∈ C'.R ↔ f ∈ C0.R := by
  rw [← SetLike.mem_coe, hRel.1]; exact P'.injective.mem_set_image

theorem exists_monomialCoords_eq_apply_logCoord (hRel : IsImageChart P' C0 C') (i : Fin C0.r) : ∃ i' : Fin C'.r, C'.x i' = P' (C0.x i) := by
  obtain ⟨hr, hx⟩ := hRel.2
  exact ⟨Fin.cast hr.symm i, by rw [hx]; simp⟩

theorem exists_logCoord_apply_eq_monomialCoords (hRel : IsImageChart P' C0 C') (i' : Fin C'.r) : ∃ i : Fin C0.r, C'.x i' = P' (C0.x i) := by
  obtain ⟨hr, hx⟩ := hRel.2
  exact ⟨_, hx i'⟩

theorem preservesRingAndMonomials_and_movesVisibly_rescaleFamily (hRel : IsImageChart P' C0 C') (hP' : IsIsometricEmbedding η' P') (hL' : IsImageOf P' L')
    (τ' : L' → PowerSeries L') (α' : PowerSeriesHom k K' Unit) (hmove : IsConstantCoeffSection α')
    (hco : ∀ (f : K') (z : L'), (z : Ω) = P' f → ∀ n : ℕ,
      ((PowerSeries.coeff n (τ' z) : L') : Ω) = P' (coeff (Finsupp.single () n) (α' f)))
    (w : K') (u0 : Ω) (hw : P' w = u0)
    (hkeep : ∀ f : L', (f : Ω) ∈ C'.R → ∀ e, u0 ^ e * (PowerSeries.coeff e (τ' f) : L') ∈ C'.R)
    (hscale : ∀ i (f : L'), (f : Ω) = C'.x i → ∀ e, u0 ^ e * (PowerSeries.coeff e (τ' f) : L') / C'.x i ∈ C'.R) :
    C0.PreservesRingAndMonomials (rescaleFamily (fun _ => w) α') ∧
      ((∃ (f : L') (e : ℕ), 0 < e ∧
        (((f : Ω) ∈ C'.R ∧ ‖u0 ^ e * (PowerSeries.coeff e (τ' f) : L')‖ = 1) ∨
         ∃ i, (f : Ω) = C'.x i ∧ ‖u0 ^ e * (PowerSeries.coeff e (τ' f) : L') / C'.x i‖ = 1)) →
        MovesVisibly C0.R (Set.range C0.x) (rescaleFamily (fun _ => w) α')) := by
  have himg : ∀ (f : K') (z : L'), (z : Ω) = P' f → ∀ d,
      P' (coeff d (rescaleFamily (fun _ => w) α' f)) = u0 ^ d () * ((PowerSeries.coeff (d ()) (τ' z) : L') : Ω) := by
    intro f z hz d
    rw [coeff_rescaleFamily, map_mul, map_pow, hw, hco f z hz]
  have hz : ∀ f : K', ∃ z : L', (z : Ω) = P' f := fun f => ⟨⟨P' f, (hL' _).2 ⟨f, rfl⟩⟩, rfl⟩
  have hkeeps : ∀ f ∈ C0.R, ∀ d, coeff d (rescaleFamily (fun _ => w) α' f) ∈ C0.R := by
    intro f hf d
    obtain ⟨z, hz⟩ := hz f
    rw [← apply_mem_centerRing_iff_mem_localRing hRel, himg f z hz]
    exact hkeep z (by rw [hz]; exact (apply_mem_centerRing_iff_mem_localRing hRel f).2 hf) _
  have hsc : ∀ i d, coeff d (rescaleFamily (fun _ => w) α' (C0.x i)) / C0.x i ∈ C0.R := by
    intro i d
    obtain ⟨i', hi'⟩ := exists_monomialCoords_eq_apply_logCoord hRel i
    obtain ⟨z, hz⟩ := hz (C0.x i)
    rw [← apply_mem_centerRing_iff_mem_localRing hRel, map_div₀, himg _ z hz, ← hi']
    exact hscale i' z (by rw [hz, hi']) _
  refine ⟨⟨fun f hf d => hkeeps f hf d, fun i => ?_⟩, ?_⟩
  · refine ⟨C (C0.x i)⁻¹ * rescaleFamily (fun _ => w) α' (C0.x i), fun d => ?_, ?_, ?_⟩
    · rw [coeff_C_mul, mul_comm, ← div_eq_mul_inv]; exact hsc i d
    · rw [map_mul, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_rescaleFamily]
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, one_mul, Finsupp.single_zero]
      rw [coeff_zero_eq_constantCoeff_apply, hmove]
      exact inv_mul_cancel₀ (C0.x_ne i)
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (C0.x_ne i), map_one, one_mul]
  · rintro ⟨f, e, he, h | ⟨i', hfx, hn⟩⟩
    · obtain ⟨f0, hf0⟩ := (hL' f).1 f.2
      refine ⟨Finsupp.single () e, Finsupp.single_ne_zero.2 he.ne', Or.inl ⟨f0, ?_, ?_⟩⟩
      · rw [← apply_mem_centerRing_iff_mem_localRing hRel, hf0]; exact h.1
      · refine isUnitIn_of_toFun_eq_one C0.cen (hkeeps f0 ((apply_mem_centerRing_iff_mem_localRing hRel f0).1 (hf0 ▸ h.1)) _) ?_
        rw [← hP'.2, himg f0 f hf0.symm]
        simpa using h.2
    · obtain ⟨i, hi⟩ := exists_logCoord_apply_eq_monomialCoords hRel i'
      refine ⟨Finsupp.single () e, Finsupp.single_ne_zero.2 he.ne', Or.inr ⟨C0.x i, ⟨i, rfl⟩, ?_⟩⟩
      refine isUnitIn_of_toFun_eq_one C0.cen (hsc i _) ?_
      rw [← hP'.2, map_div₀, himg _ f (hfx.trans hi), ← hi]
      simpa using hn

end

def numParameters {k K : Type u} [Field k] [Field K] [Algebra k K] (Ps : List (LocalPresentation k K)) : ℕ := 1 + (Ps.map LocalPresentation.N).sum

theorem numVars_le_numParameters {k K : Type u} [Field k] [Field K] [Algebra k K] (Ps : List (LocalPresentation k K)) (t : Fin Ps.length) :
    (Ps.get t).N ≤ numParameters Ps :=
  (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.get_mem Ps t))).trans (Nat.le_add_left _ _)

theorem imageSubalgebra_adjoin {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {Ω : Type u}
    [NormedField Ω] [Algebra k Ω] {s : ℕ} {i : K →ₐ[k] K'} {v : Fin s → K'} (P : K →ₐ[k] Ω) (P' : K' →ₐ[k] Ω)
    (u : Fin s → Ω) (hPi : ∀ f, P' (i f) = P f) (hPv : ∀ b, P' (v b) = u b) (A : Subalgebra k K) :
    imageSubalgebra P' (Algebra.adjoin k (i '' (A : Set K) ∪ Set.range v)) = imageSubalgebra P A ⊔ Algebra.adjoin (PrimeField Ω) (Set.range u) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨f, hf, rfl⟩ | ⟨b, rfl⟩
      · exact Algebra.mem_sup_left ⟨f, hf, (hPi f).symm⟩
      · exact Algebra.mem_sup_right (Algebra.subset_adjoin ⟨b, (hPv b).symm⟩)
    | algebraMap c => exact Algebra.mem_sup_left ⟨_, A.algebraMap_mem c, (P.commutes c).trans (P'.commutes c).symm⟩
    | add x y _ _ hx hy => rw [RingHom.map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [RingHom.map_mul]; exact mul_mem hx hy
  · refine sup_le ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨f, hf, rfl⟩
      exact ⟨i f, Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩), hPi f⟩
    · rintro _ ⟨b, rfl⟩
      exact ⟨v b, Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩), hPv b⟩

theorem chartsAlongAxesAfterGaussExtension_of_stableChart (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hExistsStableTranslationChart : Desingularization.LogResolution.StableCharts.ExistsStableTranslationChartOverAllGrounds.{u}) (hLocalUniformizationThick : ∀ m, LocalUniformizationThickOfDimLEOfCharP.{u} (ringExpChar k) m)
    (h1 : PointIsValuation k) (h8 : SetupProperties k) (hFamExt : FamilyExtendsToGaussExtension k) (g0 : ExistsUniversalAmbientFieldLargeResidue k) (g1 : SetupImageIsAffineOverGround k)
    (g2 : LocalMonomializationOverGroundOfCharP k) (g3 : ImageIsThickOfBallInvariant k) (g4 : EmbeddingExtendsToGaussExtension k) (g5 : FamilyGivesAmbientFamily k) (g6 : TorusMapsToTorus k) (g7 : ExistsImageCoordinateTranslationWithAffineCenter k) (g7' : DirectionExtendsAlongGaussExtension k)
    (g8 : ChartOverGroundLifts k) (g9 : StableChartKeepsFamilyOfThick k) (hGaussExtInvariantUnderBall : GaussExtensionInvariantUnderBall k) (hRepExtendsToGaussExt : RepresentationExtendsToGaussExtension k) (hTorusOfVariableIsFamily : TorusOfVariableIsFamily k) (n : ℕ) : ChartsAlongAxesAfterGaussExtension k n := by
  classical
  intro K _ _ j K₀ χ η A R₀ Ps hS hn hFB Ψ hΨ I _ σ l α cap g hax hcap0 hcap1 hg
  obtain ⟨hK, hloc, hMBd, hAR, -, hmin⟩ := h8 K₀ χ η A R₀ Ps hS
  obtain ⟨w, hw, hwk⟩ := h1 η hS.val
  obtain ⟨Ω, _, _, _, _, _, cΩ, hcΩ, hEmb, hBig, hBig', hcr, hT⟩ := g0 hExistsStableTranslationChart ((max (Cardinal.mk K) Cardinal.aleph0) ^ Cardinal.aleph0)
  have hroomK : max (Cardinal.mk K) Cardinal.aleph0 < cΩ :=
    (Cardinal.self_le_power _ Cardinal.one_le_aleph0).trans_lt hcΩ
  obtain ⟨P, hP⟩ := hEmb K ((le_max_left _ _).trans_lt hroomK) w hwk
  have hPi : IsIsometricEmbedding η P := ⟨hS.val, fun f => by rw [← hw f, ← hP f]; rfl⟩
  obtain ⟨hL, hGr, hind, hAff⟩ := g1 K₀ χ η A R₀ Ps P hS hPi
  have hcardL : Cardinal.mk (adjoinTuple (overPrimeSubfield (K₀.map P)) fun i => P (χ i)) ≤ Cardinal.mk K :=
    Cardinal.mk_le_of_surjective (f := fun f : K => ⟨P f, (hL _).2 ⟨f, rfl⟩⟩) fun z => by
      obtain ⟨f, hf⟩ := (hL z).1 z.2
      exact ⟨f, Subtype.ext hf⟩
  have hcard0 : Cardinal.mk (overPrimeSubfield (K₀.map P)) ≤ Cardinal.mk K :=
    (Cardinal.mk_le_of_injective (IntermediateField.inclusion_injective le_sup_left)).trans hcardL
  obtain ⟨a, ha⟩ := hBig.gaussS _ (hcardL.trans_lt ((le_max_left _ _).trans_lt hroomK)) (numParameters Ps) (fun _ => 1)
    fun _ => one_pos
  let eP : ∀ t : Fin Ps.length, Fin (Ps.get t).N ↪ Fin (numParameters Ps) := fun t => Fin.castLEEmb (numVars_le_numParameters Ps t)
  have h1' : ∀ t : Fin Ps.length, ∃ S, IsFamily η R₀ S (Ps.get t) ∧
      ∃ b ∈ S, b ≠ 0 ∧ ∀ f ∈ A, ∃ m : ℕ, b ^ m * f ∈ S := fun t => by
    obtain ⟨S, hSf⟩ := hS.fam _ (List.get_mem Ps t)
    exact ⟨S, hSf, exists_pow_mul_mem_of_fg A S hS.fg hSf.frac⟩
  choose S hSf b hbS hb0 hbA using h1'
  choose FF hrep hgrp using fun t : Fin Ps.length =>
    g5 cΩ η P _ a R₀ (S t) (Ps.get t) (eP t) hBig hroomK hPi hL hK ha hS.cen (hSf t)
  have htor : ∀ i, ∃ t, (FF t).IsTorusAction (overPrimeSubfield (K₀.map P)) (fun i => P (χ i)) i := fun i => by
    obtain ⟨p, hp, htor⟩ := hS.exists_isTorusFamily i
    obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hp
    exact ⟨t, g6 η P _ a K₀ χ i (Ps.get t) (eP t) (FF t) hPi hL ha htor (hrep t)⟩
  obtain ⟨m, ⟨eI⟩⟩ := Finite.exists_equiv_fin I
  choose Ax hAxG hAxc hAxr hAxf using fun q : Fin m =>
    g7 η P _ (σ (eI.symm q)) (l _) (α _) cap hPi hL (hax _) hcap0 hcap1
  have hN : 0 < numParameters Ps := by unfold numParameters; omega
  obtain ⟨s, u, c, ℓ, C', FF', Tor, hc, hGu, hCG, hCD, hCS, hCu, hFF', hTor', hAxC⟩ :=
    hT (groundField k Ω) (overPrimeSubfield (K₀.map P)) j (fun i => P (χ i)) hGr
      ⟨hBig', ((max_le_max_right _ hcard0).trans_lt hroomK).trans_le hcr⟩ hind
      (g2 hLocalUniformizationThick _ _ hGr) (g3 η P _ hPi hL hFB) _ a hN ha _ FF hgrp htor m Ax g hAxG hg (imageSubalgebra P A) hAff
      ((Ψ ∪ Finset.univ.image b).image P) (by
        intro ψ hψ
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hψ
        refine ⟨(hL _).2 ⟨f, rfl⟩, (map_ne_zero P).2 ?_⟩
        rcases Finset.mem_union.1 hf with hf | hf
        · exact fun h => hΨ (h ▸ hf)
        · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hf
          exact hb0 t)
  refine ⟨s, fun b => (c b : ℝ), fun x => ℓ (eI x), fun b => ⟨by exact_mod_cast (hc b).1,
    by exact_mod_cast (hc b).2⟩, fun x => ?_, ?_⟩
  · obtain ⟨hcap, hfix, -⟩ := hAxC (eI x)
    have hf := hAxf (eI x)
    simp only [Equiv.symm_apply_apply] at hf
    exact ⟨hcap.trans_eq (hAxc _), fun t ht hnf => hfix t ht fun h => hnf ((hf t ht).1 h)⟩
  intro K' _ _ i v η' hV hGx
  have hcpos : ∀ b, 0 < (c b : ℝ) ∧ (c b : ℝ) ≤ 1 := fun b =>
    ⟨by exact_mod_cast (hc b).1, by exact_mod_cast (hc b).2.le⟩
  have hGuL : IsGaussTuple (normValuation Ω) (adjoinTuple (overPrimeSubfield (K₀.map P)) (fun i => P (χ i))).val u (fun b => ((c b : ℝ)).toNNReal) := by
    have : (fun b => ((c b : ℝ)).toNNReal) = c := funext fun b => Real.toNNReal_coe
    rw [this]
    exact Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_mono le_sup_left hGu
  obtain ⟨P', hP', hL', hPP', hPu⟩ := g4 η η' i v (fun b => (c b : ℝ)) P _ u hPi hL hV hGx (fun b => (hcpos b).1) hGuL
  have hGa' : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple (overPrimeSubfield (K₀.map P)) (fun i => P (χ i))) u).val a 1 :=
    Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_swap ha hGu
  have hThk := g3 η' P' _ hP' hL' (hGaussExtInvariantUnderBall i v _ η η' hV (fun b => (hcpos b).1) hGx hS.val hFB).2
  obtain ⟨C0, hC0, hRel, hSees, hDenI⟩ := g8 η' P' _ hP' hL' C' hCG
  have hDen0 : C0.HasMonomialDenominators (Algebra.adjoin k (i '' (A : Set K) ∪ Set.range v)) :=
    hDenI _ (by rw [imageSubalgebra_adjoin P P' u hPP' hPu A]; exact hCD)
  have hvR : ∀ b, v b ∈ C0.R := fun b => hDen0.1 (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have hR0 : ∀ f ∈ R₀, i f ∈ C0.R := fun f hf =>
    hmin (C0.R.comap i) (hasCenter_comap hGx.1 C0.cen)
      (fun g hg => hDen0.1 (Algebra.subset_adjoin (Or.inl ⟨g, hg, rfl⟩))) hf
  have hSees' : ∀ ψ ∈ Ψ ∪ Finset.univ.image b, C0.IsAdaptedMonomial (i ψ) := fun ψ hψ =>
    hSees _ (by rw [hPP']; exact hCS _ (Finset.mem_image_of_mem P hψ))
  refine ⟨C0, hC0, hDen0, fun ψ hψ => hSees' ψ (Finset.mem_union_left _ hψ),
    fun b => hSees _ (by rw [hPu]; exact hCu b), fun q hq τ' hExt => ?_, fun b τ' hτi hτv => ?_,
    fun x α' hExt => ?_⟩
  · obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hq
    obtain ⟨hid, hTT, R₀', -, hcen', -, hfam', -⟩ := hFamExt η η' i v (fun b => (c b : ℝ)) R₀
      (S t) (Ps.get t) τ' hV hGx hcpos hS.val hloc hS.cen hMBd (hSf t) hExt
    have hrep' := hRepExtendsToGaussExt η η' i v (fun b => (c b : ℝ)) R₀ (S t) (Ps.get t) τ' P P' _ a (eP t) (FF t).g.toRingEquiv
      (FF' t).g.toRingEquiv hV hGx hcpos hPi hP' hL' hPP' hGa' hS.cen (hSf t) hExt (FF' t).iso (hrep t)
      (fun f => (hFF' t).1 (P f) ((hL _).2 ⟨f, rfl⟩)) (fun b => by rw [hPu]; exact (hFF' t).2.1 b)
    have hDS : C0.HasMonomialDenominators (Algebra.adjoin k (i '' (S t : Set K) ∪ Set.range v)) :=
      hasMonomialDenominators_of_isMonomial_denominator C0 hDen0 (Algebra.adjoin_le (by
          rintro _ (⟨f, hf, rfl⟩ | ⟨b, rfl⟩)
          · exact hR0 f ((hSf t).car.1 hf)
          · exact hvR b))
        (Algebra.subset_adjoin (Or.inl ⟨b t, hbS t, rfl⟩))
        (hSees' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))).1
        (pow_mul_mem_adjoin_of_pow_mul_mem (hbS t) (hbA t))
    exact g9 η' P' _ a R₀' _ ⟨(Ps.get t).N, τ', hid, i (Ps.get t).T, (Ps.get t).ε, hTT⟩ (eP t) (FF' t).g C0 C'
      hP' hL' hThk hGa' hcen' hfam' hDS hCG hRel (FF' t).iso hrep' (hFF' t).2.2
  · obtain ⟨τ₁, hid, hTT, R₀', hcen', hfam', hKS, hRepT⟩ := hTorusOfVariableIsFamily η η' i v
      (fun b => (c b : ℝ)) R₀ A b τ' hV hGx hcpos hS.val hloc hS.cen hMBd hS.frac hAR hτi hτv
    obtain ⟨ll, hgL, hgu⟩ := (hTor' b).1
    have hrepT := hRepT P' _ a ll (Tor b).g.toRingEquiv hP' hL' hGa'
      (fun f => by rw [hPP']; exact hgL _ ((hL _).2 ⟨f, rfl⟩)) (fun b' => by simp only [hPu]; exact hgu b')
    have hk := g9 η' P' _ a R₀' _ ⟨1, τ₁, hid, 1, fun _ => true, hTT⟩
      ⟨fun _ => ll, fun x y _ => Subsingleton.elim x y⟩ (Tor b).g C0 C' hP' hL' hThk hGa' hcen' hfam' hDen0 hCG hRel
      (Tor b).iso hrepT (hTor' b).2
    exact ⟨(hKS C0.R).1 hk.1, fun i => (hKS C0.R).2 _ (hk.2 i)⟩
  · obtain ⟨-, -, hAx3⟩ := hAxC (eI x)
    have hr := hAxr (eI x)
    simp only [Equiv.symm_apply_apply] at hr
    obtain ⟨τ', hτE, hτc⟩ := g7' i v P P' _ _ le_sup_left u (α x) α' (Ax (eI x)) hL hL' hPP' hPu hr hExt
    have hmove : IsConstantCoeffSection α' := isConstantCoeffSection_of_isExtensionFixing hV (hax x).1 α' hExt
    obtain ⟨hk1, hk2, hk3⟩ := hAx3 τ' hτE
    have hk := preservesRingAndMonomials_and_movesVisibly_rescaleFamily hRel hP' hL' τ' α' hmove hτc (v (ℓ (eI x))) (u (ℓ (eI x))) (hPu _) hk1 hk2
    exact ⟨hk.1, fun hlt => hk.2 (hk3 (by rw [hAxc]; exact hlt))⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
