import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.AdjoinedLocalizationEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedChartOfCompletedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison MvPolynomial
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {j : ℕ}

theorem pow_mem_piece (G : TorusGrading Λ K' j) {x : K'} {l : Fin j → ℤ} (hx : x ∈ G.pc l) (n : ℕ) : x ^ n ∈ G.pc (n • l) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hx

theorem prod_mem_piece (G : TorusGrading Λ K' j) {ι : Type*} (s : Finset ι) (x : ι → K') (l : ι → Fin j → ℤ)
    (hx : ∀ i ∈ s, x i ∈ G.pc (l i)) : ∏ i ∈ s, x i ∈ G.pc (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (hx a (Finset.mem_insert_self a s)) (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem prod_pow_mem_piece_monomialWeight (G : TorusGrading Λ K' j) {e : ℕ} (z : Fin e → K') (w : Fin e → Fin j → ℤ) (hw : ∀ i, z i ∈ G.pc (w i))
    (μ : Fin e →₀ ℕ) : ∏ i, z i ^ μ i ∈ G.pc (WeightedLimitGrading.monomialWeight w μ) :=
  prod_mem_piece G _ _ _ fun i _ => pow_mem_piece G (hw i) (μ i)

theorem exists_sum_mem_piece_eq_of_isHomogeneous (G : TorusGrading Λ K j) {A : Subalgebra Λ K} (hInv : G.IsHomogeneous A) (a : A) :
    ∃ f : (Fin j → ℤ) →₀ K, (∀ m, f m ∈ G.pc m) ∧ f.sum (fun _ x => x) = (a : K) := by
  classical
  have ha : (a : K) ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A := hInv a.2
  refine Submodule.iSup_induction _ (motive := fun x => ∃ f : (Fin j → ℤ) →₀ K, (∀ m, f m ∈ G.pc m) ∧
    f.sum (fun _ x => x) = x) ha ?_ ?_ ?_
  · intro i x hx
    refine ⟨Finsupp.single i x, fun m => ?_, by simp⟩
    rw [Finsupp.single_apply]; split_ifs with h
    · rw [← h]; exact hx.1
    · exact zero_mem _
  · exact ⟨0, fun m => zero_mem _, by simp⟩
  · intro x y hx hy
    obtain ⟨f, hf, hfs⟩ := hx
    obtain ⟨f', hf', hfs'⟩ := hy
    refine ⟨f + f', fun m => by rw [Finsupp.add_apply]; exact add_mem (hf m) (hf' m), ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hfs, hfs']

noncomputable def evalHom (A : Subalgebra Λ K) {e : ℕ} (z : Fin e → K') : MvPolynomial (Fin e) A →+* K' :=
  eval₂Hom ((algebraMap K K').comp (A.val : A →+* K)) z

theorem evalHom_eq_sum (A : Subalgebra Λ K) {e : ℕ} (z : Fin e → K') (y : MvPolynomial (Fin e) A) :
    evalHom A z y = ∑ μ ∈ y.support, algebraMap K K' ((y.coeff μ : A) : K) * ∏ i, z i ^ μ i := by
  rw [evalHom, coe_eval₂Hom, eval₂_eq']; rfl

theorem coeff_mem_piece_of_evalHom_mem_piece (G : TorusGrading Λ K j) (G' : TorusGrading Λ K' j) (hgr : ∀ l x, x ∈ G.pc l → algebraMap K K' x ∈ G'.pc l)
    {A : Subalgebra Λ K} (hInv : G.IsHomogeneous A) {e : ℕ} (z : Fin e → K') (hz : AlgebraicIndependent K z)
    (w : Fin e → Fin j → ℤ) (hw : ∀ i, z i ∈ G'.pc (w i)) (y : MvPolynomial (Fin e) A) (L : Fin j → ℤ)
    (hy : evalHom A z y ∈ G'.pc L) : ∀ μ, ((y.coeff μ : A) : K) ∈ G.pc (L - WeightedLimitGrading.monomialWeight w μ) := by
  classical
  choose f hf hfs using fun μ => exists_sum_mem_piece_eq_of_isHomogeneous G hInv (y.coeff μ)
  let c : (Fin e →₀ ℕ) → Fin j → ℤ := fun μ => L - WeightedLimitGrading.monomialWeight w μ
  let off : (Fin e →₀ ℕ) → K := fun μ => ∑ m ∈ (f μ).support.filter (· ≠ c μ), f μ m
  have hsplit : ∀ μ, ((y.coeff μ : A) : K) = f μ (c μ) + off μ := by
    intro μ
    rw [← hfs μ, Finsupp.sum, ← Finset.sum_filter_add_sum_filter_not (f μ).support (· = c μ)]
    congr 1
    rw [Finset.sum_filter, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.mp h).symm
  let Q : MvPolynomial (Fin e) K := ∑ μ ∈ y.support, MvPolynomial.monomial μ (off μ)
  have hQv : aeval z Q = evalHom A z y - ∑ μ ∈ y.support, algebraMap K K' (f μ (c μ)) * ∏ i, z i ^ μ i := by
    rw [evalHom_eq_sum, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [aeval_monomial, Finsupp.prod_pow, hsplit μ, map_add]; ring
  have hon : ∑ μ ∈ y.support, algebraMap K K' (f μ (c μ)) * ∏ i, z i ^ μ i ∈ G'.pc L := by
    refine Submodule.sum_mem _ fun μ _ => ?_
    have := G'.mul _ _ _ _ (hgr _ _ (hf μ (c μ))) (prod_pow_mem_piece_monomialWeight G' z w hw μ)
    rwa [show c μ + WeightedLimitGrading.monomialWeight w μ = L from sub_add_cancel _ _] at this
  have h1 : aeval z Q ∈ G'.pc L := by rw [hQv]; exact sub_mem hy hon
  have h2 : aeval z Q ∈ ⨆ (L' : Fin j → ℤ) (_ : L' ≠ L), G'.pc L' := by
    rw [map_sum]
    refine Submodule.sum_mem _ fun μ _ => ?_
    rw [aeval_monomial, Finsupp.prod_pow]
    simp only [off, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm' : m ≠ c μ := (Finset.mem_filter.mp hm).2
    have hne : m + WeightedLimitGrading.monomialWeight w μ ≠ L := fun h => hm' (by simp only [c]; rw [← h, add_sub_cancel_right])
    exact Submodule.mem_iSup_of_mem (m + WeightedLimitGrading.monomialWeight w μ) (Submodule.mem_iSup_of_mem hne
      (G'.mul _ _ _ _ (hgr _ _ (hf μ m)) (prod_pow_mem_piece_monomialWeight G' z w hw μ)))
  have h0 : aeval z Q = 0 :=
    (Submodule.disjoint_def.mp ((iSupIndep_def.mp G'.indep) L)) _ h1 h2
  have hQ0 : Q = 0 := (algebraicIndependent_iff_injective_aeval.mp hz) (h0.trans (map_zero _).symm)
  intro μ
  by_cases hμ : μ ∈ y.support
  · have hc := congrArg (MvPolynomial.coeff μ) hQ0
    simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', if_pos hμ, MvPolynomial.coeff_zero_apply] at hc
    rw [hsplit μ, hc, add_zero]; exact hf μ (c μ)
  · rw [MvPolynomial.notMem_support_iff.mp hμ]; simpa using zero_mem _

end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {j : ℕ}

theorem adjoinedLocalizationEquiv_algebraMap_eq_evalHom (A : Subalgebra Λ K) (h : K) (hhA : h ∈ A) (h0 : h ≠ 0) (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K')
    (hz : AlgebraicIndependent K z) (y : MvPolynomial (Fin (e₁ + e₂)) A) :
    ((adjoinedLocalizationEquiv A h hhA h0 e₁ e₂ z hz (algebraMap _ _ y) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z) : K') = evalHom A z y := by
  have e : ((Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z).val.toRingHom.comp ((adjoinedLocalizationEquiv A h hhA h0 e₁ e₂ z hz).toRingHom.comp
      (algebraMap (MvPolynomial (Fin (e₁ + e₂)) A) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.AdjoinedLocalization e₁ e₂ (⟨h, hhA⟩ : A))))) = evalHom A z := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show ((adjoinedLocalizationEquiv A h hhA h0 e₁ e₂ z hz (algebraMap _ _ (MvPolynomial.C a)) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z) : K') = _
      rw [adjoinedLocalizationEquiv_C]; simp [evalHom]
    · intro k
      show ((adjoinedLocalizationEquiv A h hhA h0 e₁ e₂ z hz (algebraMap _ _ (X k)) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z) : K') = _
      rw [adjoinedLocalizationEquiv_X]; simp [evalHom]
  exact RingHom.congr_fun e y

theorem isGradedChartMap_awayMixedLaurentExtension (G : TorusGrading Λ K j) (G' : TorusGrading Λ K' j) (hgr : ∀ l x, x ∈ G.pc l → algebraMap K K' x ∈ G'.pc l)
    {A : Subalgebra Λ K} (hInv : G.IsHomogeneous A) {h : K} (hhA : h ∈ A) (h0 : h ≠ 0) {lh : Fin j → ℤ} (hhl : h ∈ G.pc lh)
    {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') (hz : AlgebraicIndependent K z) (w : Fin (e₁ + e₂) → Fin j → ℤ)
    (hw : ∀ i, z i ∈ G'.pc (w i))
    {p n : ℕ} [Fact p.Prime] {S T' : Type u} [CommRing S] [CommRing T'] (C : StrictLogChart p n S)
    (ι : A →+* S ⧸ Ideal.span {C.definingEquation p}) (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C j)
    (hσgr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 G A (C.definingEquation p) ι) (hs : S) (hhs : ι ⟨h, hhA⟩ = Ideal.Quotient.mk _ hs)
    {n' : ℕ} (C' : StrictLogChart p n' T') (Ψ : MvPolynomial (Fin (e₁ + e₂)) S →+* T')
    (h'x : C'.monomial = Ψ (MvPolynomial.C C.monomial)) (h'F : C'.definingEquation p = Ψ (MvPolynomial.C (C.definingEquation p)))
    (V : T') (hV : Ψ (MvPolynomial.C hs * ∏ k : Fin e₁, X (Fin.castAdd e₂ k)) * V = 1)
    (𝒢' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C' j)
    (hfrac : ∀ l : Fin j → ℤ,
        (∀ (y : MvPolynomial (Fin (e₁ + e₂)) S) (k : ℕ),
          (∀ μ, y.coeff μ ∈ 𝒢.𝒜 (l + k • (lh + ∑ i : Fin e₁, w (Fin.castAdd e₂ i)) - WeightedLimitGrading.monomialWeight w μ)) →
          Ψ y * V ^ k ∈ 𝒢'.𝒜 l) ∧
        ∀ z' ∈ 𝒢'.𝒜 l, ∀ M : ℕ, ∃ (y : MvPolynomial (Fin (e₁ + e₂)) S) (k : ℕ),
          (∀ μ, y.coeff μ ∈ 𝒢.𝒜 (l + k • (lh + ∑ i : Fin e₁, w (Fin.castAdd e₂ i)) - WeightedLimitGrading.monomialWeight w μ)) ∧
          z' - Ψ y * V ^ k ∈ C'.completionIdeal ^ M)
    (ι1 : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.AdjoinedLocalization e₁ e₂ (⟨h, hhA⟩ : A) →+* T' ⧸ Ideal.span {C'.definingEquation p})
    (hc1 : ∀ (a : A) (s : S), ι a = Ideal.Quotient.mk _ s →
      ι1 (algebraMap _ _ (MvPolynomial.C a : MvPolynomial (Fin (e₁ + e₂)) A)) = Ideal.Quotient.mk _ (Ψ (MvPolynomial.C s)))
    (hX1 : ∀ k, ι1 (algebraMap _ _ (X k : MvPolynomial (Fin (e₁ + e₂)) A)) = Ideal.Quotient.mk _ (Ψ (X k)))
    (ι' : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z →+* T' ⧸ Ideal.span {C'.definingEquation p})
    (hι' : ∀ r, ι' (adjoinedLocalizationEquiv A h hhA h0 e₁ e₂ z hz r) = ι1 r) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢' G' (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z) (C'.definingEquation p) ι' := by
  classical
  set dh : Fin j → ℤ := lh + ∑ i : Fin e₁, w (Fin.castAdd e₂ i) with hdh
  set fR : MvPolynomial (Fin (e₁ + e₂)) A := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.localizingElement e₁ e₂ (⟨h, hhA⟩ : A) with hfRdef
  have hfR : fR = MvPolynomial.C (⟨h, hhA⟩ : A) * ∏ k : Fin e₁, X (Fin.castAdd e₂ k) := rfl
  set E := adjoinedLocalizationEquiv A h hhA h0 e₁ e₂ z hz
  have hle : Ideal.span {C.definingEquation p} ≤ (Ideal.span {C'.definingEquation p}).comap (Ψ.comp MvPolynomial.C) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show Ψ (MvPolynomial.C (C.definingEquation p)) ∈ Ideal.span {C'.definingEquation p}
    rw [← h'F]; exact Ideal.mem_span_singleton_self _
  let φ := Ideal.quotientMap (Ideal.span {C'.definingEquation p}) (Ψ.comp MvPolynomial.C) hle
  let E2 : MvPolynomial (Fin (e₁ + e₂)) (S ⧸ Ideal.span {C.definingEquation p}) →+* T' ⧸ Ideal.span {C'.definingEquation p} :=
    eval₂Hom φ (fun k => Ideal.Quotient.mk _ (Ψ (X k)))
  have hE2 : E2.comp (MvPolynomial.map (Ideal.Quotient.mk _)) = (Ideal.Quotient.mk (Ideal.span {C'.definingEquation p})).comp Ψ := by
    apply MvPolynomial.ringHom_ext
    · intro s; simp only [E2, RingHom.comp_apply, map_C, eval₂Hom_C]; exact Ideal.quotientMap_mk
    · intro k; simp only [E2, RingHom.comp_apply, map_X, eval₂Hom_X']
  have hE1 : ι1.comp (algebraMap _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.AdjoinedLocalization e₁ e₂ (⟨h, hhA⟩ : A))) =
      E2.comp (MvPolynomial.map ι) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨s, hs'⟩ := Ideal.Quotient.mk_surjective (ι a)
      simp only [RingHom.comp_apply, map_C, eval₂Hom_C, E2]
      rw [hc1 a s hs'.symm, ← hs']; rfl
    · intro k
      simp only [RingHom.comp_apply, map_X, E2, eval₂Hom_X']; exact hX1 k
  have hpoly : ∀ (y : MvPolynomial (Fin (e₁ + e₂)) A) (ys : MvPolynomial (Fin (e₁ + e₂)) S),
      (∀ μ, ι (y.coeff μ) = Ideal.Quotient.mk _ (ys.coeff μ)) →
      ι1 (algebraMap _ _ y) = Ideal.Quotient.mk _ (Ψ ys) := by
    intro y ys hyy
    have e1 : MvPolynomial.map ι y = MvPolynomial.map (Ideal.Quotient.mk _) ys := by
      ext μ; simp only [coeff_map, hyy]
    have := RingHom.congr_fun hE1 y
    rw [RingHom.comp_apply, RingHom.comp_apply, e1] at this
    rw [this, ← RingHom.comp_apply E2, hE2, RingHom.comp_apply]
  have hfR1 : ι1 (algebraMap _ _ fR) = Ideal.Quotient.mk _ (Ψ (MvPolynomial.C hs * ∏ k : Fin e₁, X (Fin.castAdd e₂ k))) := by
    rw [hfR]
    simp only [map_mul, map_prod, hc1 _ hs hhs, hX1]
  set winv := IsLocalization.Away.invSelf (S := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.AdjoinedLocalization e₁ e₂ (⟨h, hhA⟩ : A)) fR
  have hwinv : algebraMap _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.AdjoinedLocalization e₁ e₂ (⟨h, hhA⟩ : A)) fR * winv = 1 :=
    IsLocalization.Away.mul_invSelf fR
  have hι1w : ι1 winv = Ideal.Quotient.mk _ V := by
    have e1 : ι1 (algebraMap _ _ fR) * ι1 winv = 1 := by rw [← map_mul, hwinv, map_one]
    have e2 : ι1 (algebraMap _ _ fR) * Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) V = 1 := by
      rw [hfR1, ← map_mul, hV, map_one]
    calc ι1 winv = ι1 winv * (ι1 (algebraMap _ _ fR) * Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) V) := by rw [e2, mul_one]
      _ = Ideal.Quotient.mk _ V := by rw [← mul_assoc, mul_comm (ι1 winv), e1, one_mul]
  set vf : K' := evalHom A z fR
  have hvf : vf = algebraMap K K' h * ∏ k : Fin e₁, z (Fin.castAdd e₂ k) := by
    simp only [vf, hfR, evalHom, map_mul, map_prod, coe_eval₂Hom, eval₂_C, eval₂_X, RingHom.comp_apply]; rfl
  have hvfpc : vf ∈ G'.pc dh := by
    rw [hvf]; exact G'.mul _ _ _ _ (hgr _ _ hhl) (prod_mem_piece G' _ _ _ fun i _ => hw _)
  have hvf0 : vf ≠ 0 := by
    rw [hvf]
    refine mul_ne_zero ((map_ne_zero _).mpr h0) (Finset.prod_ne_zero_iff.mpr fun i _ => hz.ne_zero _)
  have hval : ∀ (r : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.AdjoinedLocalization e₁ e₂ (⟨h, hhA⟩ : A)) (y : MvPolynomial (Fin (e₁ + e₂)) A) (k : ℕ),
      r * algebraMap _ _ (fR ^ k) = algebraMap _ _ y → ((E r : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z) : K') * vf ^ k = evalHom A z y := by
    intro r y k hry
    have := congrArg (fun x => ((E x : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z) : K')) hry
    simp only [map_mul, map_pow, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at this
    rw [adjoinedLocalizationEquiv_algebraMap_eq_evalHom, adjoinedLocalizationEquiv_algebraMap_eq_evalHom] at this
    exact this
  refine ⟨fun l a ha => ?_, fun l s hs M => ?_⟩
  · obtain ⟨r, rfl⟩ := E.surjective a
    obtain ⟨⟨y, ⟨_, k, rfl⟩⟩, hyk⟩ := IsLocalization.surj (Submonoid.powers fR) r
    have hyk' : r * algebraMap _ _ (fR ^ k) = algebraMap _ _ y := hyk
    have hv := hval r y k hyk'
    have hyL : evalHom A z y ∈ G'.pc (l + k • dh) := by
      rw [← hv]; exact G'.mul _ _ _ _ ha (pow_mem_piece G' hvfpc k)
    have hcoef := coeff_mem_piece_of_evalHom_mem_piece G G' hgr hInv z hz w hw y _ hyL
    choose sμ hsμ hmk using fun μ => hσgr.1 _ (y.coeff μ) (hcoef μ)
    let ys : MvPolynomial (Fin (e₁ + e₂)) S := ∑ μ ∈ y.support, MvPolynomial.monomial μ (sμ μ)
    have hys : ∀ μ, ys.coeff μ = if μ ∈ y.support then sμ μ else 0 := by
      intro μ; simp only [ys, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    have hwt : ∀ μ, ys.coeff μ ∈ 𝒢.𝒜 (l + k • dh - WeightedLimitGrading.monomialWeight w μ) := by
      intro μ; rw [hys]; split_ifs
      · exact hsμ μ
      · exact zero_mem _
    have hyy : ∀ μ, ι (y.coeff μ) = Ideal.Quotient.mk _ (ys.coeff μ) := by
      intro μ; rw [hys]; split_ifs with hμ
      · exact (hmk μ).symm
      · rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero, map_zero]
    refine ⟨Ψ ys * V ^ k, (hfrac l).1 ys k hwt, ?_⟩
    rw [hι']
    have e1 : ι1 r * ι1 (algebraMap _ _ fR) ^ k = Ideal.Quotient.mk _ (Ψ ys) := by
      rw [← map_pow, ← map_pow, ← map_mul, hyk', hpoly y ys hyy]
    have e2 : ι1 (algebraMap _ _ fR) ^ k * Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) V ^ k = 1 := by
      rw [← mul_pow, hfR1, ← map_mul, hV, map_one, one_pow]
    calc Ideal.Quotient.mk _ (Ψ ys * V ^ k) = ι1 r * ι1 (algebraMap _ _ fR) ^ k *
          Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) V ^ k := by rw [e1, map_mul, map_pow]
      _ = ι1 r := by rw [mul_assoc, e2, mul_one]
  · obtain ⟨N, hN⟩ := AdicIdealPolynomial.exists_span_pow_le_span (C'.definingEquation p) C'.monomial C'.g (by rw [StrictLogChart.definingEquation]; ring) M
    obtain ⟨y, k, hwt, hyk⟩ := (hfrac l).2 s hs N
    have h1 : s - Ψ y * V ^ k ∈ Ideal.span {C'.definingEquation p, C'.monomial ^ M} := hN hyk
    obtain ⟨c1, d1, hcd⟩ := Ideal.mem_span_pair.mp h1
    choose aμ haμ yy hyy using fun μ => hσgr.2 _ (y.coeff μ) (hwt μ) M
    let ya : MvPolynomial (Fin (e₁ + e₂)) A := ∑ μ ∈ y.support, MvPolynomial.monomial μ (aμ μ)
    let Yy : MvPolynomial (Fin (e₁ + e₂)) S := ∑ μ ∈ y.support, MvPolynomial.monomial μ (yy μ)
    have hya : ∀ μ, ya.coeff μ = if μ ∈ y.support then aμ μ else 0 := by
      intro μ; simp only [ya, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    have hYy : ∀ μ, Yy.coeff μ = if μ ∈ y.support then yy μ else 0 := by
      intro μ; simp only [Yy, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    let r : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.AdjoinedLocalization e₁ e₂ (⟨h, hhA⟩ : A) := algebraMap _ _ ya * winv ^ k
    have hr : r * algebraMap _ _ (fR ^ k) = algebraMap _ _ ya := by
      simp only [r, map_pow]
      rw [mul_assoc, ← mul_pow, mul_comm winv, hwinv, one_pow, mul_one]
    refine ⟨E r, ?_, ?_⟩
    · have hv := hval r ya k hr
      have hyaL : evalHom A z ya ∈ G'.pc (l + k • dh) := by
        rw [evalHom_eq_sum]
        refine Submodule.sum_mem _ fun μ _ => ?_
        have hcμ : ((ya.coeff μ : A) : K) ∈ G.pc (l + k • dh - WeightedLimitGrading.monomialWeight w μ) := by
          rw [hya]; split_ifs
          · exact haμ μ
          · simpa using zero_mem _
        have := G'.mul _ _ _ _ (hgr _ _ hcμ) (prod_pow_mem_piece_monomialWeight G' z w hw μ)
        rwa [sub_add_cancel] at this
      have e3 : ((E r : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z) : K') = evalHom A z ya * (vf⁻¹) ^ k := by
        rw [← hv, mul_assoc, ← mul_pow, mul_inv_cancel₀ hvf0, one_pow, mul_one]
      rw [e3]
      have := G'.mul _ _ _ _ hyaL (pow_mem_piece G' (G'.inv _ _ hvfpc) k)
      rwa [smul_neg, add_neg_cancel_right] at this
    · have hyy' : ∀ μ, ι (ya.coeff μ) =
          Ideal.Quotient.mk _ ((y - MvPolynomial.C (C.monomial ^ M) * Yy).coeff μ) := by
        intro μ
        rw [AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul, hya, hYy]
        split_ifs with hμ
        · rw [map_sub, ← hyy μ]; ring
        · rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero, mul_zero, sub_zero, map_zero]
      have e4 : ι1 r = Ideal.Quotient.mk _ (Ψ (y - MvPolynomial.C (C.monomial ^ M) * Yy)) *
          Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) V ^ k := by
        simp only [r, map_mul, map_pow, hι1w, hpoly ya _ hyy']
      refine ⟨d1 + Ψ Yy * V ^ k, ?_⟩
      rw [hι', e4]
      have e5 : Ψ (MvPolynomial.C (C.monomial ^ M)) = C'.monomial ^ M := by rw [map_pow, map_pow, h'x]
      have e6 : Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (C'.definingEquation p * c1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
      have e7 : s = Ψ y * V ^ k + (C'.definingEquation p * c1 + C'.monomial ^ M * d1) := by linear_combination -hcd
      rw [e7]
      simp only [map_add, map_sub, map_mul, map_pow, e5, e6, ← h'x]
      ring

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
