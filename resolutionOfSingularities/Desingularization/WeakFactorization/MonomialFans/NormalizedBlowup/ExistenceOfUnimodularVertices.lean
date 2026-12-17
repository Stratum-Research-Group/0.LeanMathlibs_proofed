import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.ComponentWeights
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

private theorem not_isUnitIn_localizationAt_of_mem_aux {k K : Type u} [Field k] [Field K] [Algebra k K]
    {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) {x : A} (hx : x ∈ P) :
    ¬ _root_.Desingularization.LogRegularModels.IsUnitIn (_root_.Desingularization.LogRegularModels.localizationAt A P) (x : K) := by
  have h1P : (1 : A) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h)
  have key : ∀ z ∈ _root_.Desingularization.LogRegularModels.localizationAt A P, ∃ s : A, s ∉ P ∧ (s : K) * z ∈ A := by
    intro z hz
    unfold _root_.Desingularization.LogRegularModels.localizationAt at hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with hz | ⟨b, hb, rfl⟩
      · exact ⟨1, h1P, by simpa using hz⟩
      · refine ⟨b, hb, ?_⟩
        have hb0 : (b : K) ≠ 0 := by
          intro h
          apply hb
          have : b = 0 := Subtype.ext h
          rw [this]
          exact P.zero_mem
        rw [mul_inv_cancel₀ hb0]
        exact A.one_mem
    | algebraMap c => exact ⟨1, h1P, by simpa using A.algebraMap_mem c⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, hsx⟩ := hx
      obtain ⟨t, ht, hty⟩ := hy
      refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
      have : ((s * t : A) : K) * (x + y) = (t : K) * ((s : K) * x) + (s : K) * ((t : K) * y) := by
        push_cast; ring
      rw [this]
      exact A.add_mem (A.mul_mem t.2 hsx) (A.mul_mem s.2 hty)
    | mul x y _ _ hx hy =>
      obtain ⟨s, hs, hsx⟩ := hx
      obtain ⟨t, ht, hty⟩ := hy
      refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
      have : ((s * t : A) : K) * (x * y) = ((s : K) * x) * ((t : K) * y) := by
        push_cast; ring
      rw [this]
      exact A.mul_mem hsx hty
  rintro ⟨-, hx0, hinv⟩
  obtain ⟨s, hs, hsx⟩ := key _ hinv
  apply hs
  have : s = (⟨(s : K) * (x : K)⁻¹, hsx⟩ : A) * x := by
    apply Subtype.ext
    simp [hx0]
  rw [this]
  exact P.mul_mem_left _ hx

theorem div_mem_of_generator_powers {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ' : Subalgebra k K} {g' : K} (hg' : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.IsMonomialGenerator π ξ' g') {a b : K}
    {na nb : ℕ} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn ξ' (a / g' ^ na)) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn ξ' (b / g' ^ nb)) (hb0 : b ≠ 0) (hle : nb ≤ na) :
    a / b ∈ ξ' ∧ (nb < na → a / b ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ') := by
  obtain ⟨⟨hgR, hg0, -⟩, hgnu, -⟩ := hg'
  obtain ⟨haR, ha0, hainv⟩ := ha
  obtain ⟨hbR, hb0', hbinv⟩ := hb
  have hgpow : ∀ n : ℕ, g' ^ n ≠ 0 := fun n => pow_ne_zero _ hg0
  have ha0' : a ≠ 0 := fun h => ha0 (by rw [h, zero_div])
  obtain ⟨d, rfl⟩ : ∃ d, na = nb + d := ⟨na - nb, by omega⟩
  have hsplit : a / b = (a / g' ^ (nb + d)) * (b / g' ^ nb)⁻¹ * g' ^ d := by
    rw [pow_add]
    field_simp
  refine ⟨?_, fun hlt => ⟨?_, ?_⟩⟩
  · rw [hsplit]
    exact ξ'.mul_mem (ξ'.mul_mem haR hbinv) (ξ'.pow_mem hgR _)
  · rw [hsplit]
    exact ξ'.mul_mem (ξ'.mul_mem haR hbinv) (ξ'.pow_mem hgR _)
  · rintro ⟨-, hab0, habinv⟩
    apply hgnu
    refine ⟨hgR, hg0, ?_⟩
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have : g'⁻¹ = (a / b)⁻¹ * (a / g' ^ (nb + (e + 1))) * (b / g' ^ nb)⁻¹ * g' ^ e := by
      rw [pow_add, pow_succ]
      field_simp
    rw [this]
    exact ξ'.mul_mem (ξ'.mul_mem (ξ'.mul_mem habinv haR) hbinv) (ξ'.pow_mem hgR _)

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K} {KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

theorem intPairing_sub_left (a b w : Fin m → ℤ) : intPairing (a - b) w = intPairing a w - intPairing b w := by
  unfold intPairing
  simp [sub_mul, Finset.sum_sub_distrib]

theorem exists_isUnimodularVertex_of_two_le_card (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hKK : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK) (hM : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R)
    (hsnc : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X KK, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X D) R) {R : Subalgebra k K} (hR : R ∈ X) {g : Fin m → ℤ}
    (hg : g ∈ newtonExponents X D ξ KK (componentIndices ξ R)) (hp : IsPointedAt (componentIndices ξ R) (newtonExponents X D ξ KK (componentIndices ξ R)) g)
    (hcard : 2 ≤ (componentIndices ξ R).card) :
    ∃ r u : Fin m → Fin m → ℤ, IsUnimodularVertex (componentIndices ξ R) (newtonExponents X D ξ KK (componentIndices ξ R)) g r u := by
  classical
  obtain ⟨L⟩ := nonempty_localMonomialChart hX hR
  have hΓnn : ∀ γ ∈ newtonExponents X D ξ KK (componentIndices ξ R), ∀ i, 0 ≤ γ i :=
    fun γ hγ => (newtonExponents_nonneg hX hR hγ).2
  have hΓS : ∀ γ ∈ newtonExponents X D ξ KK (componentIndices ξ R), SupportedIn (componentIndices ξ R) γ :=
    fun γ hγ => (newtonExponents_nonneg hX hR hγ).1
  have hK := ideal_eq_span_newtonMonomials hX hKK hM hR L
  obtain ⟨A, a₀, hch, hAX, hRA, hgen⟩ := L.exists_generating_chart hX hKK hR
    (Finset.finite_toSet _) (fun γ hγ => hΓnn γ hγ) hK
  obtain ⟨M, hMeq, hQM, hspec, hch'⟩ := L.exists_blowup_chart hX hKK hR hΓnn hch hAX hgen hg
  have hMiff : ∀ c, SupportedIn (componentIndices ξ R) c →
      (c ∈ vertexMonoid (componentIndices ξ R) (newtonExponents X D ξ KK (componentIndices ξ R)) g ↔
        L.toChartExponents c ∈ M) := by
    intro c hc
    rw [L.mem_vertexMonoid_iff _ hΓS (hΓS g hg) hc, ← hMeq, SetLike.mem_coe]
  have hsharp : ∀ a, a ∈ M → -a ∈ M → a = 0 := by
    intro a ha hna
    have h1 := (hMiff _ (L.ofChartExponents_supportedIn a)).2 (by rwa [L.toChartExponents_ofChartExponents])
    have hsn : SupportedIn (componentIndices ξ R) (-L.ofChartExponents a) := fun i hi => by
      simp [L.ofChartExponents_supportedIn a i hi]
    have h2 := (hMiff _ hsn).2 (by rwa [map_neg, L.toChartExponents_ofChartExponents])
    have h0 := hp _ h1 h2
    rw [← L.toChartExponents_ofChartExponents a, h0, map_zero]
  have hAR : A ≤ R := by
    obtain ⟨p, -, rfl⟩ := hRA
    intro x hx
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl hx)
  have hlm_add : ∀ a b : Fin L.chart.r → ℤ, laurentMonomial L.chart.e (a + b) =
      laurentMonomial L.chart.e a * laurentMonomial L.chart.e b :=
    Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.laurentMonomial_add L.chart.e
  set Ep : Set K := {f | ∃ a ∈ M, a ≠ 0 ∧ f = laurentMonomial L.chart.e a} with hEp
  set Sp : Submodule R K := Submodule.span R Ep with hSp
  have hRmul : ∀ x ∈ R, ∀ y ∈ Sp, x * y ∈ Sp := by
    intro x hx y hy
    have : x * y = (⟨x, hx⟩ : R) • y := (Subalgebra.smul_def (⟨x, hx⟩ : R) y).symm
    rw [this]
    exact Sp.smul_mem _ hy
  have hEmul : ∀ a ∈ M, ∀ y ∈ Sp, laurentMonomial L.chart.e a * y ∈ Sp := by
    intro a ha y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, hb0, rfl⟩ := hy
      rw [← hlm_add]
      refine Submodule.subset_span ⟨a + b, M.add_mem ha hb, ?_, rfl⟩
      intro hab
      apply hb0
      refine hsharp b hb ?_
      have : -b = a := (eq_neg_of_add_eq_zero_left hab).symm
      rw [this]; exact ha
    | zero => rw [mul_zero]; exact Sp.zero_mem
    | add y z _ _ hy hz => rw [mul_add]; exact Sp.add_mem hy hz
    | smul r y _ hy =>
      have : laurentMonomial L.chart.e a * (r • y) = r • (laurentMonomial L.chart.e a * y) := by
        rw [Subalgebra.smul_def, Subalgebra.smul_def]; ring
      rw [this]
      exact Sp.smul_mem r hy
  set A' : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ M, f = laurentMonomial L.chart.e a}) with hA'
  have hA'mul : ∀ x ∈ A', ∀ y ∈ Sp, x * y ∈ Sp := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨a, ha, rfl⟩
      · exact hRmul x (hAR hx)
      · exact hEmul a ha
    | algebraMap c => exact hRmul _ (R.algebraMap_mem c)
    | add x z _ _ hx hz => intro y hy; rw [add_mul]; exact Sp.add_mem (hx y hy) (hz y hy)
    | mul x z _ _ hx hz => intro y hy; rw [mul_assoc]; exact hx _ (hz y hy)
  have h1 : (1 : K) ∉ Sp := by
    intro h1
    obtain ⟨c, t, htE, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 h1
    have hβ : ∀ x ∈ t, ∃ a ∈ M, a ≠ 0 ∧ x = laurentMonomial L.chart.e a := fun x hx => htE hx
    choose! β hβM hβ0 hβe using hβ
    set cv : Fin L.chart.r → ℤ := fun l => ∑ x ∈ t, ((-(β x l)).toNat : ℤ) with hcv
    have hcv0 : ∀ l, 0 ≤ cv l := fun l => Finset.sum_nonneg (fun x _ => by positivity)
    have hbc : ∀ x ∈ t, ∀ l, 0 ≤ β x l + cv l := by
      intro x hx l
      have h1 : ((-(β x l)).toNat : ℤ) ≤ cv l :=
        Finset.single_le_sum (f := fun x => ((-(β x l)).toNat : ℤ)) (fun x _ => by positivity) hx
      have h2 : -(β x l) ≤ ((-(β x l)).toNat : ℤ) := by omega
      linarith
    set G : Set (Fin m → ℤ) := (fun x => L.ofChartExponents (β x + cv)) '' (t : Set K) with hG
    have hofnn : ∀ a : Fin L.chart.r → ℤ, (∀ l, 0 ≤ a l) → ∀ i, 0 ≤ L.ofChartExponents a i := by
      intro a ha i
      by_cases h : ∃ l, L.index l = i
      · obtain ⟨l, rfl⟩ := h
        rw [L.ofChartExponents_index]
        exact ha l
      · rw [L.ofChartExponents_of_not_mem_range _ h]
    have hGnn : ∀ γ ∈ G, ∀ i, 0 ≤ γ i := by
      rintro γ ⟨x, hx, rfl⟩
      exact hofnn _ (hbc x hx)
    have hmono : ∀ a, L.monomial (L.ofChartExponents a) = laurentMonomial L.chart.e a := by
      intro a
      rw [L.monomial_eq, L.toChartExponents_ofChartExponents]
    have hmem : L.monomial (L.ofChartExponents cv) ∈
        _root_.Desingularization.LogRegularModels.spanIn R (L.monomial '' G) := by
      rw [hmono]
      have hexp : laurentMonomial L.chart.e cv = ∑ x ∈ t, c x • laurentMonomial L.chart.e (β x + cv) := by
        have e1 : laurentMonomial L.chart.e cv = laurentMonomial L.chart.e cv * 1 := (mul_one _).symm
        rw [e1, ← hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [Subalgebra.smul_def, Subalgebra.smul_def, hlm_add, ← hβe x hx]
        ring
      rw [hexp]
      show _ ∈ (Submodule.span R (L.monomial '' G) : Set K)
      exact Submodule.sum_mem _ (fun x hx =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, hmono _⟩))
    obtain ⟨γ, ⟨x, hx, rfl⟩, hle⟩ := L.exists_le_of_monomial_mem_span hX hR G hGnn (hofnn _ hcv0) hmem
    apply hβ0 x hx
    apply hsharp _ (hβM x hx)
    apply hQM
    rw [L.mem_chartMonoid_iff]
    intro l
    have := hle (L.index l) (L.index_mem_componentIndices l)
    simp only [L.ofChartExponents_index, Pi.add_apply, Pi.neg_apply] at this ⊢
    linarith
  let I : Ideal A' :=
    { carrier := {x | (x : K) ∈ Sp}
      add_mem' := fun {x y} hx hy => by simpa using Sp.add_mem hx hy
      zero_mem' := by simpa using Sp.zero_mem
      smul_mem' := fun c x hx => by simpa [smul_eq_mul] using hA'mul c c.2 x hx }
  have hItop : I ≠ ⊤ := by
    intro h
    apply h1
    have : (1 : A') ∈ I := by rw [h]; trivial
    have h' : ((1 : A') : K) ∈ Sp := this
    simpa using h'
  obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal I hItop
  set R' := _root_.Desingularization.LogRegularModels.localizationAt A' P with hR'
  have hR'A : R' ∈ _root_.Desingularization.LogRegularModels.spec A' := ⟨P, hPmax.isPrime, rfl⟩
  have hnu : ∀ a ∈ M, a ≠ 0 → ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (laurentMonomial L.chart.e a) := by
    intro a ha ha0
    have hmem : laurentMonomial L.chart.e a ∈ A' := Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)
    have hxI : (⟨_, hmem⟩ : A') ∈ I := Submodule.subset_span ⟨a, ha, ha0, rfl⟩
    exact not_isUnitIn_localizationAt_of_mem_aux hPmax.isPrime (hIP hxI)
  obtain ⟨C, φ, hφs, hCQ, -, hφunit, -⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord
      k K (_root_.Desingularization.LogRegularModels.pullback X D) A' _ _ _ L.chart.e M L.chart.y L.chart.W a₀ hch' R' hR'A
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R' := ⟨A', hch'.1, hR'A⟩
  obtain ⟨f, hf⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffMonoidFree
      k K (_root_.Desingularization.LogRegularModels.pullback X D) R' hpt C).1 (hsnc R' (hspec hR'A))
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hu := hφunit v
    rw [hv, Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.laurentMonomial_zero, div_one] at hu
    have hmemc := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.unitMonomialExponentMemUnitFaceGroup
      k K (_root_.Desingularization.LogRegularModels.pullback X D) A' _ _ _ L.chart.e M L.chart.y L.chart.W a₀ hch' R' hR'A v hu
    have hle : AddSubgroup.closure {b | b ∈ M ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R' (laurentMonomial L.chart.e b)} ≤ ⊥ := by
      rw [AddSubgroup.closure_le]
      rintro b ⟨hbM, hbu⟩
      by_contra hb0
      exact hnu b hbM (by simpa using hb0) hbu
    simpa using hle hmemc
  let E : (Fin L.chart.r → ℤ) ≃+ (Fin C.r → ℤ) := AddEquiv.ofBijective φ ⟨hinj, hφs⟩
  have hrc : L.chart.r = C.r := by
    have := E.toIntLinearEquiv.finrank_eq
    simpa using this
  let G : (Fin L.chart.r → ℤ) ≃+ (Fin L.chart.r → ℤ) :=
    E.trans (f.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr hrc)).toAddEquiv)
  have hGapp : ∀ a l, G a l = f (φ a) (finCongr hrc l) := fun a l => rfl
  refine L.exists_isUnimodularVertex_of_addEquiv _ g G ?_
  intro c hc
  rw [hMiff c hc]
  constructor
  · intro hcM l
    have hq : φ (L.toChartExponents c) ∈ C.Q := by
      rw [hCQ]
      exact ⟨_, hcM, rfl⟩
    rw [hGapp]
    exact (hf _).1 hq _
  · intro hG
    have hq : φ (L.toChartExponents c) ∈ C.Q := by
      refine (hf _).2 (fun i => ?_)
      have := hG ((finCongr hrc).symm i)
      rw [hGapp, Equiv.apply_symm_apply] at this
      exact this
    rw [hCQ] at hq
    obtain ⟨b, hbM, hb⟩ := hq
    rwa [← hinj hb]

theorem exists_isUnimodularVertex (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hKK : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK) (hM : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R)
    (hsnc : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X KK, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X D) R) {R : Subalgebra k K} (hR : R ∈ X) {g : Fin m → ℤ}
    (hg : g ∈ newtonExponents X D ξ KK (componentIndices ξ R)) (hp : IsPointedAt (componentIndices ξ R) (newtonExponents X D ξ KK (componentIndices ξ R)) g) :
    ∃ r u : Fin m → Fin m → ℤ, IsUnimodularVertex (componentIndices ξ R) (newtonExponents X D ξ KK (componentIndices ξ R)) g r u := by
  rcases le_or_gt (componentIndices ξ R).card 1 with h | h
  · exact exists_isUnimodularVertex_of_card_le_one hX hR hg hp h
  · exact exists_isUnimodularVertex_of_two_le_card hX hKK hM hsnc hR hg hp h

end
end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
