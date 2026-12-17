import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.MonomialParameterIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.ConormalQuotientProjective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ExistenceOfGradedRegularPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.WeightedHomogeneousAvoidance
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.FrameOfWeightedQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.SymmetricAlgebraProjection
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.StrictNormalCrossingsOfChart
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.StrictNormalCrossingsBundleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.NonUnitFractions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.SymmetricAlgebraVectorBundle
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularityOfLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.GradedIdempotentSplitting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.SymmetricAlgebraIdealGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.GradedNakayama
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.RegularQuotientOfSnc
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraGrading
universe u

lemma isWeightedHomogeneous_sub {σ M R : Type*} [CommRing R] [AddCommMonoid M] {w : σ → M} {a b : MvPolynomial σ R} {m : M}
    (ha : IsWeightedHomogeneous w a m) (hb : IsWeightedHomogeneous w b m) : IsWeightedHomogeneous w (a - b) m := by
  intro c hc
  by_contra hne
  apply hc
  rw [AddMonoidAlgebra.coeff_sub_apply, ha.coeff_eq_zero c hne, hb.coeff_eq_zero c hne, sub_zero]

lemma comap_span_image_eq_ker_sup_span {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Surjective f) (S : Set A) :
    (Ideal.span (f '' S)).comap f = RingHom.ker f ⊔ Ideal.span S := by
  rw [← Ideal.map_span, Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, sup_comm]

theorem isPrime_symmetricAlgebraIdeal_sup_span_of_isPrime {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] {r N₀ m' : ℕ} {M : Type} [AddCommGroup M]
    (w : Fin r ⊕ Fin N₀ → M) (d : Fin m' → M) (II : Ideal (PresentationRing Λ r N₀)) (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀))
    (hidem : ∀ i j, (E * E - E) i j ∈ II) (hE : ∀ i j, IsWeightedHomogeneous w (E i j) (d j - d i))
    (hG : ∃ G : Set (PresentationRing Λ r N₀), II = Ideal.span G ∧ ∀ g ∈ G, ∃ e, IsWeightedHomogeneous w g e)
    (x : PresentationRing Λ r N₀) (hx : ∃ e, IsWeightedHomogeneous w x e) (hp : (II ⊔ Ideal.span {x}).IsPrime) :
    (symmetricAlgebraIdeal II E ⊔ Ideal.span {symInclusion (m' := m') x}).IsPrime ∧
      (symmetricAlgebraIdeal II E ⊔ Ideal.span {symInclusion (m' := m') x}).comap (symInclusion (m' := m')).toRingHom =
        II ⊔ Ideal.span {x} := by
  obtain ⟨G, hGeq, hGh⟩ := hG
  have hsym : symmetricAlgebraIdeal (II ⊔ Ideal.span {x}) E = symmetricAlgebraIdeal II E ⊔ Ideal.span {symInclusion (m' := m') x} := by
    simp only [symmetricAlgebraIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    rw [sup_right_comm]
  have hid' : ∀ i j, (E * E - E) i j ∈ II ⊔ Ideal.span {x} := fun i j => Ideal.mem_sup_left (hidem i j)
  have hG' : ∃ G : Set (PresentationRing Λ r N₀), II ⊔ Ideal.span {x} = Ideal.span G ∧
      ∀ g ∈ G, ∃ e, IsWeightedHomogeneous w g e := by
    refine ⟨G ∪ {x}, by rw [Ideal.span_union, hGeq], ?_⟩
    rintro g (hg | hg)
    · exact hGh g hg
    · rw [Set.mem_singleton_iff.1 hg]; exact hx
  obtain ⟨h1, h2, -⟩ := symmetricAlgebraIsVectorBundle Λ r N₀ m' M w d (II ⊔ Ideal.span {x}) E hp hid' hE hG'
  rw [hsym] at h1 h2
  exact ⟨h1, h2⟩

theorem existsGradedPresentationFreeConormal_of_gradedNakayama (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] {p₀ : ℕ}
    [Fact p₀.Prime] [CharP κ p₀] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p₀ κ red s t φ) (hGI : ExistsGradedIdempotentSplitting.{u}) (hGen : SymmetricAlgebraIdealGeneration.{u}) (hNak : GradedNakayama.{u})
    (hInd : SymmetricAlgebraFamilyIndepModSq.{u}) (hRegularQuotientOfSnc : RegularQuotientOfStrictNormalCrossings Λ) : ExistsGradedPresentationFreeConormal Λ hB := by
  classical
  intro K₂ _ _ _ jj r F₂ AA₀ α Xs hChart hX hα hSnc hpull hXprime hXdist hXdeg hpF hsc1
  obtain ⟨N₀, w₀, ψ₀, y₀, y', G₀, hsurj, hψX, hw₀X, hw₀, hker, hG₀, hy'inj, hy'ne, hwy₀, hFF₀, hy'l, hreg, _hXpow⟩ :=
    existsGradedRegularPresentation Λ hB K₂ jj r F₂ AA₀ α Xs hChart hX hα hSnc hpull hXprime hXdeg hpF hsc1
  set II := RingHom.ker ψ₀.toRingHom with hII
  set p := F₂.p with hp
  have hpp : p = p₀ := hpF
  set FF₀ : PresentationRing Λ r N₀ := (p : PresentationRing Λ r N₀) - monomialX α * X (Sum.inr y₀) with hFFdef
  have hFF₀II : FF₀ ∈ II := by
    show ψ₀ FF₀ = 0
    rw [hFFdef, hpp]; exact hFF₀
  let FF : Fin (1 + m) → PresentationRing Λ r N₀ := monomialParameterFamily p₀ α t (X (Sum.inr y₀)) (fun l => X (Sum.inr (y' l)))
  have hFFa : ∀ j, FF j = C (Fin.append ![(p₀ : Λ)] t j) - monomialX α * X (Sum.inr (Fin.append ![y₀] y' j)) :=
    fun j => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.CotangentIndependence.monomialParameterFamily_apply p₀ α t y₀ y' j
  have hFF0 : FF (Fin.castAdd m 0) = FF₀ := by
    rw [hFFa, hFFdef, hpp]; simp [Fin.append_left]
  have hFFl : ∀ l, FF (Fin.natAdd 1 l) = C (t l) - monomialX α * X (Sum.inr (y' l)) := by
    intro l; rw [hFFa]; simp [Fin.append_right]
  have hFFII : ∀ j, FF j ∈ II := by
    intro j
    induction j using Fin.addCases with
    | left j0 => rw [Subsingleton.elim j0 0, hFF0]; exact hFF₀II
    | right l => rw [hFFl]; exact (hy'l l).2
  have hinjY : Function.Injective (Fin.append ![y₀] y' : Fin (1 + m) → Fin N₀) := by
    intro a b hab
    induction a using Fin.addCases with
    | left a0 =>
      induction b using Fin.addCases with
      | left b0 => rw [Subsingleton.elim a0 b0]
      | right lb =>
        simp [Fin.append_left, Fin.append_right] at hab
        exact absurd hab.symm (hy'ne lb)
    | right la =>
      induction b using Fin.addCases with
      | left b0 =>
        simp [Fin.append_left, Fin.append_right] at hab
        exact absurd hab (hy'ne la)
      | right lb =>
        simp [Fin.append_right] at hab
        rw [hy'inj hab]
  obtain ⟨-, hΛrl, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.CotangentIndependence.isRegularLocalRing_and_isPartOfRegularSystemOfParameters (p₀ : Λ) t hB.maxl hB.dim
  have hΛreg : IsRegularRing Λ := isRegularRing_iff.2 fun q _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.localizationAtPrimeIsRegular Λ q
  have hP₀reg : IsRegularRing (PresentationRing Λ r N₀) := inferInstance
  have hind : ∀ (Q : Ideal (PresentationRing Λ r N₀)) [Q.IsPrime], II ≤ Q →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence.IndependentInCotangentSpace (fun j => algebraMap _ (Localization.AtPrime Q) (FF j)) :=
    fun Q _ hQ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.monomialParameterFamilyIndepModSq Λ hB r N₀ α y₀ y' hinjY Q (fun k => hQ (hFFII k))
  have hNN := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.conormalQuotientByIndependentFamilyProjective (PresentationRing Λ r N₀) II (1 + m) FF hFFII hP₀reg hreg hind).1
  have hIIprime : II.IsPrime := RingHom.ker_isPrime _
  set m' := G₀.card
  set n : Fin m' → PresentationRing Λ r N₀ := fun k => (G₀.equivFin.symm k).1 with hndef
  have hnG : ∀ k, n k ∈ G₀ := fun k => (G₀.equivFin.symm k).2
  choose d hd using fun k => hG₀ (n k) (hnG k)
  have hrange : Set.range n = (G₀ : Set (PresentationRing Λ r N₀)) := by
    ext x; constructor
    · rintro ⟨k, rfl⟩; exact hnG k
    · intro hx; exact ⟨G₀.equivFin ⟨x, hx⟩, by simp [hndef]⟩
  have hIIn : II = Ideal.span (Set.range n) := by rw [hrange, ← hker]
  have hnII : ∀ k, n k ∈ II := fun k => hIIn ▸ Ideal.subset_span ⟨k, rfl⟩
  have hgen : II ≤ Ideal.span (Set.range n) ⊔ II ^ 2 ⊔ Ideal.span (Set.range FF) := by
    conv_lhs => rw [hIIn]
    exact le_sup_left.trans le_sup_left
  have hg₀h : IsWeightedHomogeneous w₀ (X (Sum.inr y₀) : PresentationRing Λ r N₀) (-(∑ i, α i • w₀ (Sum.inl i))) := by
    have := isWeightedHomogeneous_X Λ w₀ (Sum.inr y₀)
    rw [hwy₀] at this; simpa [hw₀X] using this
  have hhh : ∀ l, IsWeightedHomogeneous w₀ (X (Sum.inr (y' l)) : PresentationRing Λ r N₀) (-(∑ i, α i • w₀ (Sum.inl i))) := by
    intro l
    have := isWeightedHomogeneous_X Λ w₀ (Sum.inr (y' l))
    rw [(hy'l l).1] at this; simpa [hw₀X] using this
  have hFFh : ∀ j, IsWeightedHomogeneous w₀ (FF j) 0 := by
    intro j
    induction j using Fin.addCases with
    | left j0 => rw [Subsingleton.elim j0 0, hFF0, hFFdef]; exact ExistsSmoothHomogeneousLocalization.isWeightedHomogeneous_natCast_sub_monomialX_mul w₀ α p _ hg₀h
    | right l =>
      rw [hFFl]
      have h2 := (ExistsSmoothHomogeneousLocalization.isWeightedHomogeneous_monomialX (Λ := Λ) (N := N₀) w₀ α).mul (hhh l)
      rw [add_neg_cancel] at h2
      exact isWeightedHomogeneous_sub (isWeightedHomogeneous_C w₀ (t l)) h2
  obtain ⟨E, hEh, hEE, hEn, hErel⟩ := hGI Λ r N₀ m' (1 + m) (Fin (jj + r) → ℤ) w₀ II FF n d hFFII
    ⟨G₀, hker, hG₀⟩ hFFh (fun k => ⟨hnII k, hd k⟩) hgen hNN
  have hEE' : ∀ i j, (E * E - E) i j ∈ II := fun i j => Ideal.pow_le_self two_ne_zero (hEE i j)
  obtain ⟨hIprime, hcomap, _honto, hloc, _⟩ := symmetricAlgebraIsVectorBundle Λ r N₀ m' _ w₀ d II E hIIprime hEE' hEh ⟨G₀, hker, hG₀⟩
  set I := symmetricAlgebraIdeal II E with hIdef
  set w := extendedWeights w₀ d with hwdef
  set dg : Fin (jj + r) → ℤ := ∑ i, α i • torusWeight jj r i with hdg
  have hIspan : I = Ideal.span (bundleIdealGenerators (G₀ : Set (PresentationRing Λ r N₀)) E) := by rw [hIdef, hker, symmetricAlgebraIdeal_span_eq_span_bundleIdealGenerators]
  have hGh := isWeightedHomogeneous_of_mem_bundleIdealGenerators w₀ d (G₀ : Set (PresentationRing Λ r N₀)) E (fun g hg => hG₀ g hg) hEh
  have hinj : Function.Injective (algebraMap Λ (PresentationRing Λ r (N₀ + m') ⧸ I)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq] at hc
    have h1 := Ideal.Quotient.eq_zero_iff_mem.1 hc
    have h2 : (C c : PresentationRing Λ r N₀) ∈ II := by
      rw [← hcomap]; simpa [symInclusion] using h1
    have h3 : ψ₀ (C c) = 0 := h2
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes] at h3
    have h4 : algebraMap Λ K₂ c = 0 := by
      have := congrArg (fun x : AA₀ => (x : K₂)) h3
      simpa using this
    exact (FaithfulSMul.algebraMap_injective Λ K₂) (by rw [h4, map_zero])
  have hFI : symInclusion (m' := m') FF₀ ∈ I := by
    have : FF₀ ∈ I.comap (symInclusion (m' := m')).toRingHom := by rw [hcomap]; exact hFF₀II
    exact this
  have hFFsym : symInclusion (m' := m') FF₀ = (p : PresentationRing Λ r (N₀ + m')) - monomialX α * symInclusion (m' := m') (X (Sum.inr y₀)) := by
    rw [hFFdef, map_sub, map_mul, symInclusion_monomialX, symInclusion_natCast]
  have hpmem : (p : PresentationRing Λ r (N₀ + m')) ∈ Ideal.span {monomialX α} ⊔ I := by
    have : (p : PresentationRing Λ r (N₀ + m')) = monomialX α * symInclusion (m' := m') (X (Sum.inr y₀)) + symInclusion (m' := m') FF₀ := by
      rw [hFFsym]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      (Ideal.mem_sup_right hFI)
  have hwX : ∀ i, w (Sum.inl i) = torusWeight jj r i := fun i => by simp [hwdef, extendedWeights, hw₀X]
  have hgdeg : IsWeightedHomogeneous w (monomialX (Λ := Λ) (N := N₀ + m') α) dg := by
    have := ExistsSmoothHomogeneousLocalization.isWeightedHomogeneous_monomialX (Λ := Λ) (N := N₀ + m') w α
    simp only [hwX] at this; exact this
  have hgdeg₀ : IsWeightedHomogeneous w₀ (monomialX (Λ := Λ) (N := N₀) α) dg := by
    have := ExistsSmoothHomogeneousLocalization.isWeightedHomogeneous_monomialX (Λ := Λ) (N := N₀) w₀ α
    simp only [hw₀X] at this; exact this
  have hgA : ψ₀ (monomialX (Λ := Λ) (N := N₀) α) = ∏ i, Xs i ^ α i := by simp [monomialX, map_prod, hψX]
  have hpullA : ∀ R ∈ spec AA₀, pullback F₂.X F₂.π R = spanIn R {((∏ i, Xs i ^ α i : AA₀) : K₂)} := by
    intro R hR; rw [hpull R (hX ▸ hR)]; simp
  have hsncA := ringStrictNormalCrossingsOfChart Λ K₂ AA₀ (pullback F₂.X F₂.π) (∏ i, Xs i ^ α i) hChart (fun R hR => hSnc R (hX ▸ hR)) hpullA
  have hsnc : ∀ (Q : Ideal (PresentationRing Λ r (N₀ + m') ⧸ I)) [Q.IsPrime],
      IsSncAtPrime Q (Ideal.Quotient.mk I (monomialX α)) := by
    intro Q _
    have := strictNormalCrossingsLiftsToBundleQuotient Λ r N₀ m' AA₀ ψ₀.toRingHom II E (monomialX α) hsurj rfl hIIprime hIprime hcomap
      (fun Q hQ hle => by
        obtain ⟨h, J, h1, _, h3, h4⟩ := hloc Q hQ hle
        exact ⟨h, J, h1, h3, h4⟩)
      (fun Q' _ => by
        have : ψ₀.toRingHom (monomialX (Λ := Λ) (N := N₀) α) = ∏ i, Xs i ^ α i := hgA
        rw [this]; exact hsncA Q') Q
    rwa [symInclusion_monomialX] at this
  have hInv : F₂.G.IsHomogeneous AA₀ := HomogeneousGenerators.isHomogeneous_of_generators_mem_piece F₂.G AA₀ ψ₀ hsurj w₀ hw₀
  have hgpc : ((∏ i, Xs i ^ α i : AA₀) : K₂) ∈ F₂.G.pc dg := by
    rw [← hgA]; exact mem_piece_of_isWeightedHomogeneous F₂.G ψ₀ w₀ hw₀ hgdeg₀
  have hpull₂ : ∀ R ∈ F₂.X, pullback F₂.X F₂.π R = spanIn R {((∏ i, Xs i ^ α i : AA₀) : K₂)} :=
    fun R hR => hpullA R (hX ▸ hR)
  have hS2 := exists_isWeightedHomogeneous_not_mem_of_le_prime F₂.G ψ₀ hsurj w₀ hw₀ d I hcomap dg
    ((gradedChartBoundaryProperties Λ K₂ (jj + r) F₂ AA₀ (∏ i, Xs i ^ α i) dg hChart hX hInv hgpc hpull₂).2.2)
  obtain ⟨K₃, _, _, _, F₃, AA, j, hAAchart, hF₃X, hF₃p, hF₃snc, hF₃pull, hF₃deg⟩ :=
    existsFrameOfWeightedQuotient_of_isNoetherianRing Λ (Fin r ⊕ Fin (N₀ + m')) (jj + r) w I (monomialX α) dg p hIprime hinj
      ⟨bundleIdealGenerators (G₀ : Set (PresentationRing Λ r N₀)) E, hIspan, hGh⟩ F₂.p_prime F₂.p_nonunit hpmem hgdeg hsnc hS2
  have hle : RingHom.ker ψ₀ ≤ I.comap (symInclusion (m' := m')) := fun x hx => by
    have : x ∈ I.comap (symInclusion (m' := m')).toRingHom := by rw [hcomap]; exact hx
    exact this
  set e₀ := Ideal.quotientKerAlgEquivOfSurjective hsurj
  set φ : AA₀ →ₐ[Λ] AA :=
    ((j : _ →ₐ[Λ] AA).comp (Ideal.quotientMapₐ I (symInclusion (m' := m')) hle)).comp e₀.symm.toAlgHom with hφdef
  have hφ : ∀ P, φ (ψ₀ P) = j (Ideal.Quotient.mk I (symInclusion (m' := m') P)) := by
    intro P
    simp [hφdef, e₀]
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, rfl⟩ := hsurj x
    rw [hφ] at hx
    have h1 : symInclusion (m' := m') P ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.1 ((EmbeddingLike.map_eq_zero_iff (f := j)).1 hx)
    have h2 : P ∈ II := by rw [← hcomap]; exact h1
    exact h2
  have hgrad : ∀ l (x : AA₀), (x : K₂) ∈ F₂.G.pc l → ((φ x : AA) : K₃) ∈ F₃.G.pc l := by
    intro l x hx
    obtain ⟨P, hP, rfl⟩ := exists_isWeightedHomogeneous_preimage F₂.G ψ₀ hsurj w₀ hw₀ hx
    rw [hφ]; exact hF₃deg l (symInclusion P) (isWeightedHomogeneous_symInclusion w₀ d hP)
  have hφg : φ (∏ i, Xs i ^ α i) = j (Ideal.Quotient.mk I (monomialX α)) := by rw [← hgA, hφ, symInclusion_monomialX]
  have hpull₃ : ∀ R ∈ F₃.X, pullback F₃.X F₃.π R = spanIn R {((φ (∏ i, Xs i ^ α i) : AA) : K₃)} := by
    intro R hR; rw [hφg]; exact hF₃pull R hR
  have hlocQ : ∀ Q : Ideal AA₀, Q.IsPrime → ∃ (h : AA₀) (e : ℕ) (z : Fin e → AA), h ∉ Q ∧ (h : K₂) ∈ F₂.G.pc 0 ∧
      (∀ k, ∃ l, ((z k : AA) : K₃) ∈ F₃.G.pc l) ∧
      (∀ q : MvPolynomial (Fin e) AA₀, MvPolynomial.eval₂ φ.toRingHom z q = 0 → q = 0) ∧
      ∀ a : AA, ∃ (k : ℕ) (q : MvPolynomial (Fin e) AA₀), φ h ^ k * a = MvPolynomial.eval₂ φ.toRingHom z q := by
    intro Q hQ
    have hQ' : (Q.comap ψ₀.toRingHom).IsPrime := by have := hQ; infer_instance
    have hle' : II ≤ Q.comap ψ₀.toRingHom := fun x hx => by
      rw [Ideal.mem_comap, RingHom.mem_ker.1 hx]; exact Q.zero_mem
    obtain ⟨h, J, hhQ, hh0, hJ1, hJ2⟩ := hloc _ hQ' hle'
    have hh : ψ₀ h ≠ 0 := fun h0 => hhQ (by show ψ₀ h ∈ Q; rw [h0]; exact Q.zero_mem)
    exact ⟨ψ₀ h, J.card, fiberCoord ψ₀ E j J, hhQ, mem_piece_of_isWeightedHomogeneous F₂.G ψ₀ w₀ hw₀ hh0,
      fun k => ⟨d _, by unfold fiberCoord; exact hF₃deg _ _ (isWeightedHomogeneous_symVar w₀ d _)⟩,
      eq_zero_of_eval₂_fiberCoord_eq_zero ψ₀ E j φ hφ hsurj J h hh hJ2, exists_pow_mul_eq_eval₂_fiberCoord ψ₀ E j φ hφ J h hJ1⟩
  obtain ⟨alg, tower, hcoe, honto, hloctriv, hpullUp⟩ :=
    symmetricAlgebraProjectionIsLocallyTrivial Λ K₂ K₃ (jj + r) F₂ F₃ AA₀ AA φ (∏ i, Xs i ^ α i) hChart hX hAAchart hF₃X hφinj hgrad hpull₂ hpull₃ hlocQ
  set ψ : PresentationRing Λ r (N₀ + m') →ₐ[Λ] AA := (j : _ →ₐ[Λ] AA).comp (Ideal.Quotient.mkₐ Λ I) with hψdef
  have hψ : ∀ x, ψ x = j (Ideal.Quotient.mk I x) := fun x => rfl
  have hψker : RingHom.ker ψ.toRingHom = I := by
    ext x
    rw [RingHom.mem_ker]
    show ψ x = 0 ↔ x ∈ I
    rw [hψ, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hψsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (j.symm y)
    exact ⟨x, by rw [hψ, hx, AlgEquiv.apply_symm_apply]⟩
  obtain ⟨hfI, hFFI', hIle⟩ := hGen Λ r N₀ m' (1 + m) II FF n E hFFII hnII hgen hEE hEn
  set g₀' : PresentationRing Λ r (N₀ + m') := symInclusion (m' := m') (X (Sum.inr y₀)) with hg₀'
  let hh : Fin m → PresentationRing Λ r (N₀ + m') := fun l => symInclusion (m' := m') (X (Sum.inr (y' l)))
  let F0 : PresentationRing Λ r (N₀ + m') := (p : PresentationRing Λ r (N₀ + m')) - monomialX α * g₀'
  let H : Fin m → PresentationRing Λ r (N₀ + m') := fun l => C (t l) - monomialX α * hh l
  have hFFs : ∀ j, symInclusion (m' := m') (FF j) = Fin.append ![F0] H j := by
    intro j
    induction j using Fin.addCases with
    | left j0 => rw [Subsingleton.elim j0 0, hFF0, hFFsym]; simp [Fin.append_left, F0]
    | right l =>
      rw [hFFl, map_sub, map_mul, symInclusion_monomialX]
      simp [Fin.append_right, H, hh, symInclusion]
  have hR : (Set.range fun j => symInclusion (m' := m') (FF j)) = {F0} ∪ Set.range H := by
    ext x
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      induction j using Fin.addCases with
      | left j0 => left; rw [Subsingleton.elim j0 0, hFFs]; simp [Fin.append_left]
      | right l => right; exact ⟨l, by rw [hFFs]; simp [Fin.append_right]⟩
    · rintro (rfl | ⟨l, rfl⟩)
      · exact ⟨Fin.castAdd m 0, by rw [hFFs]; simp [Fin.append_left]⟩
      · exact ⟨Fin.natAdd 1 l, by rw [hFFs]; simp [Fin.append_right]⟩
  set J : Ideal (PresentationRing Λ r (N₀ + m')) := Ideal.span (Set.range (symGenerator n E) ∪ {F0} ∪ Set.range H) with hJdef
  have hJ : Ideal.span (Set.range (symGenerator n E) ∪ Set.range fun j => symInclusion (m' := m') (FF j)) = J := by
    rw [hJdef, Set.union_assoc, hR]
  have hJh : ∀ g ∈ Set.range (symGenerator n E) ∪ {F0} ∪ Set.range H, ∃ e, IsWeightedHomogeneous w g e := by
    intro g hg
    rw [Set.union_assoc, ← hR] at hg
    rcases hg with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨d i, isWeightedHomogeneous_symGenerator w₀ d n E hd hEh i⟩
    · exact ⟨0, isWeightedHomogeneous_symInclusion w₀ d (hFFh j)⟩
  have hJI : J ≤ I := by
    rw [← hJ, Ideal.span_le]
    rintro g (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact hfI i
    · exact hFFI' j
  have hIleSupSq : I ≤ J ⊔ I ^ 2 := by rw [← hJ]; exact hIle
  obtain ⟨δ₁, hδh, hδ1, hδI⟩ := hNak Λ r (N₀ + m') (Fin (jj + r) → ℤ) w I J ⟨_, hIspan, hGh⟩ ⟨_, rfl, hJh⟩ hJI hIleSupSq
  have hfun : (Fin.append (Fin.append ![F0] H) (symGenerator n E) : Fin (1 + m + m') → PresentationRing Λ r (N₀ + m')) =
      Fin.append (fun i => symInclusion (m' := m') (FF i)) (symGenerator n E) := by
    funext k
    induction k using Fin.addCases with
    | left j => rw [Fin.append_left, Fin.append_left, hFFs]
    | right l => rw [Fin.append_right, Fin.append_right]
  have hXi : ∀ i, (II ⊔ Ideal.span {(X (Sum.inl i) : PresentationRing Λ r N₀)}).IsPrime := by
    intro i
    have h := comap_span_image_eq_ker_sup_span ψ₀.toRingHom hsurj {X (Sum.inl i)}
    rw [Set.image_singleton] at h
    have h2 : ψ₀.toRingHom (X (Sum.inl i)) = Xs i := hψX i
    rw [h2] at h
    rw [← h]
    have := hXprime i
    exact Ideal.comap_isPrime _ _
  have hXC1 : ∀ i, (I ⊔ Ideal.span {(X (Sum.inl i) : PresentationRing Λ r (N₀ + m'))}).IsPrime ∧
      (I ⊔ Ideal.span {(X (Sum.inl i) : PresentationRing Λ r (N₀ + m'))}).comap (symInclusion (m' := m')).toRingHom =
        II ⊔ Ideal.span {X (Sum.inl i)} := by
    intro i
    have := isPrime_symmetricAlgebraIdeal_sup_span_of_isPrime w₀ d II E hEE' hEh ⟨G₀, hker, hG₀⟩ (X (Sum.inl i))
      ⟨_, isWeightedHomogeneous_X Λ w₀ (Sum.inl i)⟩ (hXi i)
    rwa [symInclusion_X_inl] at this
  have hψI : RingHom.ker ψ.toRingHom = I := hψker
  have hψI' : RingHom.ker ψ.toRingHom = symmetricAlgebraIdeal II E := hψker
  have hmapX : ∀ i, Ideal.map ψ.toRingHom (I ⊔ Ideal.span {(X (Sum.inl i) : PresentationRing Λ r (N₀ + m'))}) =
      Ideal.span {ψ (X (Sum.inl i))} := by
    intro i
    rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).2 (hψI ▸ le_refl I), bot_sup_eq, Ideal.map_span,
      Set.image_singleton]
    rfl
  have hXAp : ∀ i, (Ideal.span {ψ (X (Sum.inl i))} : Ideal AA).IsPrime := by
    intro i
    rw [← hmapX i]
    have := (hXC1 i).1
    exact Ideal.map_isPrime_of_surjective hψsurj (hψI ▸ le_sup_left)
  have hmap₀ : ∀ i, Ideal.map ψ₀.toRingHom (II ⊔ Ideal.span {(X (Sum.inl i) : PresentationRing Λ r N₀)}) = Ideal.span {Xs i} := by
    intro i
    rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).2 (le_refl II), bot_sup_eq, Ideal.map_span,
      Set.image_singleton]
    congr 2
    exact hψX i
  have hXAd : ∀ i i', Ideal.span {ψ (X (Sum.inl i))} = (Ideal.span {ψ (X (Sum.inl i'))} : Ideal AA) → i = i' := by
    intro i i' h
    have h1 : I ⊔ Ideal.span {(X (Sum.inl i) : PresentationRing Λ r (N₀ + m'))} = I ⊔ Ideal.span {X (Sum.inl i')} := by
      have e1 := comap_span_image_eq_ker_sup_span ψ.toRingHom hψsurj {X (Sum.inl i)}
      have e2 := comap_span_image_eq_ker_sup_span ψ.toRingHom hψsurj {X (Sum.inl i')}
      rw [Set.image_singleton, hψI] at e1 e2
      rw [← e1, ← e2]
      exact congrArg _ h
    have h2 := congrArg (Ideal.comap (symInclusion (m' := m')).toRingHom) h1
    rw [(hXC1 i).2, (hXC1 i').2] at h2
    have h3 := congrArg (Ideal.map ψ₀.toRingHom) h2
    rw [hmap₀, hmap₀] at h3
    exact hXdist i i' h3
  have hφX : ∀ i, φ (Xs i) = ψ (X (Sum.inl i)) := fun i => by
    rw [← hψX, hφ, symInclusion_X_inl, hψ]
  have hπ : ∀ R ∈ spec AA, pullback F₃.X F₃.π R = spanIn R {∏ i, ((ψ (X (Sum.inl i)) : AA) : K₃) ^ α i} := by
    intro R hR
    rw [hpull₃ R (hF₃X ▸ hR), map_prod]
    simp [hφX]
  have hXAr : ∀ I' : Finset (Fin r), I'.Nonempty →
      ∀ P : Ideal (AA ⧸ Ideal.span ((fun i => ψ (X (Sum.inl i))) '' (I' : Set (Fin r)))), ∀ _ : P.IsPrime,
        IsRegularLocalRing (Localization.AtPrime P) := by
    intro I' hI' P _
    have h := hRegularQuotientOfSnc K₃ AA (pullback F₃.X F₃.π) α (fun i => ψ (X (Sum.inl i))) hAAchart
      (fun R hR => hF₃snc R (hF₃X ▸ hR)) hπ hα hXAp hXAd I' hI'
    exact h.isRegularLocalRing_localization P
  refine ⟨K₃, inferInstance, alg, inferInstance, tower, inferInstance, F₃, AA, hAAchart, hF₃X, honto, hloctriv,
    hF₃p, hpullUp, ?_, hF₃snc, N₀ + m', w, ψ, g₀', hh, bundleIdealGenerators (G₀ : Set (PresentationRing Λ r N₀)) E, m', symGenerator n E, δ₁,
    hψsurj, ?_, hwX, ?_, ?_, hGh, ?_, ?_, ?_, hXAr, hXAp, hXAd, ?_⟩
  · intro l x hx
    obtain ⟨a, ha, b, hb, hb0, hxab⟩ := hChart.2.1 x
    obtain ⟨a', b', e, ha', hb', hb0', hxb⟩ := exists_homogeneous_num_den_of_eq_div F₂.G ψ₀ hsurj w₀ hw₀ hx ha hb hb0 hxab
    have hb3 : algebraMap K₂ K₃ (b' : K₂) ≠ 0 := (map_ne_zero _).2 hb0'
    have hx3 : algebraMap K₂ K₃ x = ((φ a' : AA) : K₃) * ((φ b' : AA) : K₃)⁻¹ := by
      rw [← hcoe, ← hcoe, ← hxb, map_mul, mul_assoc, mul_inv_cancel₀ hb3, mul_one]
    rw [hx3]
    have := F₃.G.mul _ _ _ _ (hgrad _ a' ha') (F₃.G.inv _ _ (hgrad _ b' hb'))
    rwa [add_neg_cancel_right] at this
  · intro i
    rw [hψ, hcoe, ← hψX, hφ, symInclusion_X_inl]
  · intro v
    rw [hψ]
    exact hF₃deg (w v) (X v) (isWeightedHomogeneous_X Λ w v)
  · rw [hψker, hIspan]
  · rw [hg₀', symInclusion_X_inr]
    have := isWeightedHomogeneous_X Λ w (Sum.inr (Fin.castAdd m' y₀))
    have hw' : w (Sum.inr (Fin.castAdd m' y₀)) = -(∑ i, α i • w (Sum.inl i)) := by
      simp only [hwX]; simp only [hwdef, extendedWeights, Sum.elim_inr, Fin.addCases_left, hwy₀, hdg]
    rwa [hw'] at this
  · rw [← hFFsym, hψ, Ideal.Quotient.eq_zero_iff_mem.2 hFI, map_zero]
  · intro l
    refine ⟨?_, ?_⟩
    · show IsWeightedHomogeneous w (symInclusion (m' := m') (X (Sum.inr (y' l)))) _
      rw [symInclusion_X_inr]
      have := isWeightedHomogeneous_X Λ w (Sum.inr (Fin.castAdd m' (y' l)))
      have hw' : w (Sum.inr (Fin.castAdd m' (y' l))) = -(∑ i, α i • w (Sum.inl i)) := by
        simp only [hwX]; simp only [hwdef, extendedWeights, Sum.elim_inr, Fin.addCases_left, (hy'l l).1, hdg]
      rwa [hw'] at this
    · have h1 := hFFs (Fin.natAdd 1 l)
      rw [Fin.append_right] at h1
      show ψ (H l) = 0
      rw [← h1, hψ, Ideal.Quotient.eq_zero_iff_mem.2 (hFFI' _), map_zero]
  · refine ⟨hδh, by rw [hψker]; exact hδ1, fun k => ⟨⟨d k, isWeightedHomogeneous_symGenerator w₀ d n E hd hEh k⟩, ?_⟩,
      fun x hx => hδI x (hψI ▸ hx), fun 𝔔 h𝔔p h𝔔 => ?_⟩
    · rw [hψ, Ideal.Quotient.eq_zero_iff_mem.2 (hfI k), map_zero]
    · have := hInd Λ r N₀ m' (1 + m) II FF n E hP₀reg hreg hIIprime hFFII hnII hgen hind hEE hEn hErel 𝔔
        (hψI' ▸ h𝔔 : symmetricAlgebraIdeal II E ≤ 𝔔)
      show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence.IndependentInCotangentSpace (fun k => algebraMap _ (Localization.AtPrime 𝔔)
        ((Fin.append (Fin.append ![F0] H) (symGenerator n E) : Fin (1 + m + m') → PresentationRing Λ r (N₀ + m')) k))
      rw [hfun]; exact this

theorem existsGradedPresentationFreeConormal_of_regularQuotient (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] {p₀ : ℕ}
    [Fact p₀.Prime] [CharP κ p₀] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p₀ κ red s t φ) (hInd : SymmetricAlgebraFamilyIndepModSq.{u}) (hRegularQuotientOfSnc : RegularQuotientOfStrictNormalCrossings Λ) :
    ExistsGradedPresentationFreeConormal Λ hB :=
  existsGradedPresentationFreeConormal_of_gradedNakayama Λ hB Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.existsGradedIdempotentSplitting Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.symmetricAlgebraIdealGeneration Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.gradedNakayama hInd hRegularQuotientOfSnc

theorem existsGradedPresentationFreeConormal_of_indepModSq (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] {p₀ : ℕ}
    [Fact p₀.Prime] [CharP κ p₀] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p₀ κ red s t φ) (hInd : SymmetricAlgebraFamilyIndepModSq.{u}) : ExistsGradedPresentationFreeConormal Λ hB :=
  existsGradedPresentationFreeConormal_of_regularQuotient Λ hB hInd (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.regularQuotientOfStrictNormalCrossings Λ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
