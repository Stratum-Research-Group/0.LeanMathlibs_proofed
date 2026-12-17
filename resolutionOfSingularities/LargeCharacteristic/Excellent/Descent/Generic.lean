import LargeCharacteristic.Descent.Generic
import LargeCharacteristic.Excellent.Descent.Defs
import LargeCharacteristic.Excellent.Descent.Completion
import LargeCharacteristic.Excellent.Descent.Lift
import LargeCharacteristic.Excellent.Descent.GenericProjection
import LargeCharacteristic.Excellent.Descent.GenericSpread
import LargeCharacteristic.Excellent.Descent.GenericInv
import LargeCharacteristic.Excellent.Generic
import LargeCharacteristic.Excellent.LocalOnSpec

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open LargeCharacteristic.Descent LargeCharacteristic.Descent.GenericData

open IsLocalRing

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B]

private theorem generic_eftLocal_of_algEquiv {O O' : Type u} [CommRing O] [CommRing O'] [Algebra k O]
    [Algebra k O'] (e : O ≃ₐ[k] O') (hO : ExcLocal k d O) : ExcLocal k d O' := by
  have := hO.isLocalRing
  have := hO.isDomain
  have : Nontrivial O' := e.injective.nontrivial
  refine ⟨IsLocalRing.of_surjective' (e : O →+* O') e.surjective,
    MulEquiv.isDomain O e.symm.toMulEquiv,
    isExcellentRing_of_ringEquiv e.toRingEquiv hO.excellent, ?_, ?_⟩
  · rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
    exact hO.dim_le
  · obtain ⟨s, hs⟩ := hO.infinite_field
    refine ⟨e s, fun g hg => ?_⟩
    rw [show Polynomial.aeval (e s) g = e (Polynomial.aeval s g) from
      Polynomial.aeval_algHom_apply e.toAlgHom s g]
    exact (hs g hg).map e

private theorem generic_away_atPrime_algEquiv {B : Type u} [CommRing B] [Algebra k B] (s : B) (z : Ideal B)
    [z.IsPrime] (hs : s ∉ z) [(z.map (algebraMap B (Localization.Away s))).IsPrime] :
    Nonempty (Localization.AtPrime z ≃ₐ[k]
      Localization.AtPrime (z.map (algebraMap B (Localization.Away s)))) := by
  have hdisj : Disjoint ((Submonoid.powers s : Submonoid B) : Set B) (z : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hz
    exact hs (‹z.IsPrime›.mem_of_pow_mem n hz)
  have hcomap : (z.map (algebraMap B (Localization.Away s))).comap
      (algebraMap B (Localization.Away s)) = z :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s) (Localization.Away s) ‹_› hdisj
  have : IsLocalization.AtPrime
      (Localization.AtPrime (z.map (algebraMap B (Localization.Away s)))) z := by
    have h := IsLocalization.isLocalization_atPrime_localization_atPrime (M := Submonoid.powers s)
      (z.map (algebraMap B (Localization.Away s)))
    have e : (Ideal.comap (algebraMap B (Localization (Submonoid.powers s)))
        (z.map (algebraMap B (Localization.Away s)))).primeCompl = z.primeCompl := by
      ext x
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff]
      exact Iff.of_eq (congrArg (fun I : Ideal B => x ∉ I) hcomap)
    unfold IsLocalization.AtPrime at h ⊢
    rw [e] at h
    exact h
  exact ⟨(IsLocalization.algEquiv z.primeCompl (Localization.AtPrime z)
    (Localization.AtPrime (z.map (algebraMap B (Localization.Away s))))).restrictScalars k⟩

include p in
private theorem generic_mu_eq_rank {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B]
    (D : GenericData B) [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) (hA : IsRegularRing D.A) (z : Ideal B)
    [z.IsPrime] (hz : D.P ≤ z) (hzE : ExcLocal k d (Localization.AtPrime z)) :
    mu (Localization.AtPrime z) = D.rank := by
  obtain ⟨f, F, σ, uz, hφ, -, hx, hred⟩ :=
    GenericData.exists_weightedProjection (k := k) (p := p) D hP hA z hz
  have hrank := D.genericRankRees_projectionRank z f F σ uz hφ hx
  have hDD := isClassDD_completion p hzE
  rw [← hrank]
  exact (ClassDD.projectionRank_eq_mu hDD hred).symm

private theorem generic_away_excellent {B : Type u} [CommRing B] (hB : IsExcellentRing B) (s : B) :
    IsExcellentRing (Localization.Away s) :=
  isExcellentRing_localization (Submonoid.powers s) _ hB

private theorem generic_away_isPrime {B : Type u} [CommRing B] (s : B) (z : Ideal B) [z.IsPrime] (hs : s ∉ z) :
    (z.map (algebraMap B (Localization.Away s))).IsPrime := by
  apply IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) _ z ‹_›
  rw [Set.disjoint_left]
  rintro _ ⟨n, rfl⟩ hz
  exact hs (‹z.IsPrime›.mem_of_pow_mem n hz)

private theorem generic_primeR_mono {B : Type u} [CommRing B] (D : GenericData B) {z z' : Ideal B} (h : z ≤ z') :
    D.primeR z ≤ D.primeR z' := by
  unfold GenericData.primeR
  apply Ideal.span_mono
  apply Set.union_subset_union_left
  exact Set.image_mono (Ideal.map_mono h)

private theorem generic_away_isLocalization_atPrime {B : Type u} [CommRing B] (s : B) (q : Ideal B) [q.IsPrime]
    (hs : s ∉ q) [(q.map (algebraMap B (Localization.Away s))).IsPrime] :
    letI : Algebra (Localization.Away s) (Localization.AtPrime q) :=
      (IsLocalization.Away.lift s
        (IsLocalization.map_units (Localization.AtPrime q) (⟨s, hs⟩ : q.primeCompl))).toAlgebra
    IsLocalization.AtPrime (Localization.AtPrime q) (q.map (algebraMap B (Localization.Away s))) := by
  set ψ := IsLocalization.Away.lift (S := Localization.Away s) s
    (IsLocalization.map_units (Localization.AtPrime q) (⟨s, hs⟩ : q.primeCompl)) with hψdef
  let : Algebra (Localization.Away s) (Localization.AtPrime q) := ψ.toAlgebra
  have hψ : ∀ b : B, ψ (algebraMap B (Localization.Away s) b) = algebraMap B _ b := fun b =>
    IsLocalization.lift_eq _ b
  have : IsScalarTower B (Localization.Away s) (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq fun b => (hψ b).symm
  have hdisj : Disjoint ((Submonoid.powers s : Submonoid B) : Set B) (q : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hz
    exact hs (‹q.IsPrime›.mem_of_pow_mem n hz)
  have hcomap : (q.map (algebraMap B (Localization.Away s))).comap
      (algebraMap B (Localization.Away s)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s) (Localization.Away s) ‹_› hdisj
  have hle : Submonoid.powers s ≤ q.primeCompl := Submonoid.powers_le.mpr hs
  have h1 := IsLocalization.isLocalization_of_submonoid_le (Localization.Away s)
    (Localization.AtPrime q) (Submonoid.powers s) q.primeCompl hle
  refine IsLocalization.isLocalization_of_is_exists_mul_mem (Localization.AtPrime q)
    (q.primeCompl.map (algebraMap B (Localization.Away s)))
    (q.map (algebraMap B (Localization.Away s))).primeCompl ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩ h
    apply ha
    rw [← hcomap]
    exact h
  · rintro ⟨x, hx⟩
    obtain ⟨⟨t, ⟨_, n, rfl⟩⟩, e⟩ := IsLocalization.surj (Submonoid.powers s) x
    refine ⟨algebraMap B (Localization.Away s) (s ^ n), ⟨t, ?_, ?_⟩⟩
    · intro ht
      have h2 : x * algebraMap B (Localization.Away s) (s ^ n) ∈
          q.map (algebraMap B (Localization.Away s)) := by
        rw [e]
        exact Ideal.mem_map_of_mem _ ht
      rcases (‹(q.map (algebraMap B (Localization.Away s))).IsPrime›).mem_or_mem h2 with h3 | h3
      · exact hx h3
      · have : s ^ n ∈ q := by
          rw [← hcomap]
          exact h3
        exact hs (‹q.IsPrime›.mem_of_pow_mem n this)
    · simp only
      rw [mul_comm]
      exact e.symm

private theorem generic_infinite_of_ringHom {O K : Type*} [CommRing O] [Field K] [Algebra k O]
    (hO : ∃ s : O, ∀ g : Polynomial k, g ≠ 0 → IsUnit (Polynomial.aeval s g)) (ψ : O →+* K) :
    Infinite K := by
  obtain ⟨s, hs⟩ := hO
  let φ : Polynomial k →+* K := Polynomial.eval₂RingHom (ψ.comp (algebraMap k O)) (ψ s)
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hne
    have h1 : φ g = ψ (Polynomial.aeval s g) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      rfl
    rw [h1] at hg
    exact ((hs g hne).map ψ).ne_zero hg
  exact Infinite.of_injective φ hφ

theorem generic_mu_le (g : Gauge (d + 2)) (hg : g.Good p) (hB : IsExcellentRing B)
    (q : Ideal B) [q.IsPrime] (hq : ExcLocal k d (Localization.AtPrime q))
    (hdesc : DescentAt g (Localization.AtPrime q)) :
    ∃ s : B, s ∉ q ∧ ∀ (z : Ideal B) [z.IsPrime], q ≤ z → s ∉ z →
      ExcLocal k d (Localization.AtPrime z) →
        mu (Localization.AtPrime z) ≤ mu (Localization.AtPrime q) := by
  obtain ⟨s, hs, D, hdom, hPp, hPh, hPq, -, -, hA, -, -⟩ :=
    exists_genericData g hg hB q hq hdesc
  refine ⟨s, hs, fun z _ hqz hsz hzE => ?_⟩
  have := hPp
  have := hdom
  have : (z.map (algebraMap B (Localization.Away s))).IsPrime := generic_away_isPrime s z hsz
  have : (q.map (algebraMap B (Localization.Away s))).IsPrime := generic_away_isPrime s q hs
  obtain ⟨ez⟩ := generic_away_atPrime_algEquiv (k := k) s z hsz
  obtain ⟨eq⟩ := generic_away_atPrime_algEquiv (k := k) s q hs
  have h1 := generic_mu_eq_rank (p := p) D hPh hA (z.map (algebraMap B (Localization.Away s)))
    (hPq.trans (Ideal.map_mono hqz)) (generic_eftLocal_of_algEquiv ez hzE)
  have h2 := generic_mu_eq_rank (p := p) D hPh hA (q.map (algebraMap B (Localization.Away s))) hPq
    (generic_eftLocal_of_algEquiv eq hq)
  have e1 := (congr_ringEquiv g ez.toRingEquiv).1
  have e2 := (congr_ringEquiv g eq.toRingEquiv).1
  omega

theorem generic_inv_ge (g : Gauge (d + 2)) (hg : g.Good p) (hB : IsExcellentRing B)
    (q : Ideal B) [q.IsPrime] (hq : ExcLocal k d (Localization.AtPrime q))
    (hdesc : DescentAt g (Localization.AtPrime q)) :
    ∃ s : B, s ∉ q ∧ ∀ (z : Ideal B) [z.IsPrime], q ≤ z → s ∉ z →
      ExcLocal k d (Localization.AtPrime z) →
        mu (Localization.AtPrime z) = mu (Localization.AtPrime q) →
          inv g (Localization.AtPrime q) ≤ inv g (Localization.AtPrime z) := by
  classical
  obtain ⟨s, hs, D, hdom, hPp, hPh, hPq, hμ, hnorm, hA, ⟨h, t, hqt, hht, hCreg⟩, f, u, hlift⟩ :=
    exists_genericData g hg hB q hq hdesc
  have hB' := generic_away_excellent hB s
  have := hPp
  have := hdom
  have : CharP D.A p := charP_of_injective_algebraMap (algebraMap k D.A).injective p
  have hq' : (q.map (algebraMap B (Localization.Away s))).IsPrime := generic_away_isPrime s q hs
  obtain ⟨eq⟩ := generic_away_atPrime_algEquiv (k := k) s q hs
  have hqE' := generic_eftLocal_of_algEquiv eq hq
  have hrank : D.rank = mu (Localization.AtPrime q) := by
    rw [← generic_mu_eq_rank (p := p) D hPh hA (q.map (algebraMap B (Localization.Away s))) hPq hqE']
    exact (congr_ringEquiv g eq.toRingEquiv).1
  have hpos : 0 < D.rank := by
    rw [hrank]
    exact one_le_mu p hq
  obtain ⟨hfin, F, hF⟩ := D.exists_isGrCharSystem hnorm hpos
  have hy : (D.primeR (q.map (algebraMap B (Localization.Away s)))).IsPrime :=
    D.primeR_isPrime _ hPq

  let ψ := IsLocalization.Away.lift (S := Localization.Away s) s
    (IsLocalization.map_units (Localization.AtPrime q) (⟨s, hs⟩ : q.primeCompl))
  let : Algebra (Localization.Away s) (Localization.AtPrime q) := ψ.toAlgebra
  have hψ : ∀ c : B, ψ (algebraMap B (Localization.Away s) c) = algebraMap B _ c := fun c =>
    IsLocalization.lift_eq _ c
  have : IsScalarTower k (Localization.Away s) (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      show algebraMap k (Localization.AtPrime q) c = ψ (algebraMap k (Localization.Away s) c)
      rw [IsScalarTower.algebraMap_apply k B (Localization.Away s), hψ,
        ← IsScalarTower.algebraMap_apply]
  have : IsLocalization.AtPrime (Localization.AtPrime q)
      (q.map (algebraMap B (Localization.Away s))) := generic_away_isLocalization_atPrime s q hs
  have hinvq := GenericData.invAtPrime_eq_inv D g hg hB' hPh hA (q.map (algebraMap B (Localization.Away s))) hPq
    (O := Localization.AtPrime q) hq hμ ⟨f, u, hlift⟩ hfin F hF
  have hinvne : inv g (Localization.AtPrime q) ≠ ⊤ := by
    rw [← psi_eq_inv_of_lift g hg hq hdesc _ _ u _ hlift]
    exact ENNReal.ofReal_ne_top

  have := hA
  have hdisjq : Disjoint ((Submonoid.powers s : Submonoid B) : Set B) (q : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ hz
    exact hs (‹q.IsPrime›.mem_of_pow_mem m hz)
  have hcomapq := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s)
    (Localization.Away s) ‹q.IsPrime› hdisjq
  have hpA : ((p : ℕ) : D.A) = 0 := by
    rw [← map_natCast (algebraMap k D.A), CharP.cast_eq_zero, map_zero]
  have hpBs : ((p : ℕ) : Localization.Away s) = 0 := by
    rw [← map_natCast (algebraMap k (Localization.Away s)), CharP.cast_eq_zero, map_zero]
  have : Algebra.FiniteType (Localization.Away s) D.A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ _ D.P)
      (Ideal.Quotient.mkₐ_surjective _ _)
  have hAexc : IsExcellentRing D.A := isExcellentRing_of_finiteType (p := p) hpBs hB'
  have hRexc : IsExcellentRing D.polyRing := isExcellentRing_of_finiteType (p := p) hpA hAexc
  have : CharP D.polyRing p := charP_of_injective_algebraMap (algebraMap k D.polyRing).injective p
  let zgen : Fin (h + D.e) → D.polyRing := fun i =>
    Sum.elim (fun j => MvPolynomial.C (t j)) MvPolynomial.X (finSumFinEquiv.symm i)
  have hyz : D.primeR (q.map (algebraMap B (Localization.Away s))) = Ideal.span (Set.range zgen) := by
    have hrange : Set.range zgen =
        Set.range (fun j => (MvPolynomial.C (t j) : D.polyRing)) ∪ Set.range MvPolynomial.X := by
      rw [show zgen = Sum.elim (fun j => MvPolynomial.C (t j)) MvPolynomial.X ∘ finSumFinEquiv.symm
        from rfl, finSumFinEquiv.symm.surjective.range_comp, Set.Sum.elim_range]
    rw [hrange]
    unfold GenericData.primeR
    rw [hqt]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
      · have h1 : MvPolynomial.C a ∈ (Ideal.span (Set.range t)).map (MvPolynomial.C : D.A →+* D.polyRing) :=
          Ideal.mem_map_of_mem _ ha
        rw [Ideal.map_span, ← Set.range_comp] at h1
        exact Ideal.span_mono Set.subset_union_left h1
      · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
    · apply Ideal.span_mono
      rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact Or.inl ⟨t j, Ideal.subset_span ⟨j, rfl⟩, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
  have hhy : (D.primeR (q.map (algebraMap B (Localization.Away s)))).height = ((h + D.e : ℕ) : ℕ∞) := by
    rw [GenericData.genericPrimeR_height_eq D, hht]
    push_cast
    rfl
  have hCy : IsRegularRing (D.polyRing ⧸ D.primeR (q.map (algebraMap B (Localization.Away s)))) := by
    obtain ⟨eC⟩ := GenericData.genericPrimeR_quotient_equiv D (q.map (algebraMap B (Localization.Away s)))
    have := hCreg
    exact IsRegularRing.of_ringEquiv (eC.trans (Ideal.quotEquivOfEq hqt)).symm
  have hinf : Infinite (D.primeR (q.map (algebraMap B (Localization.Away s)))).ResidueField := by
    let ρ : B →+* Localization.AtPrime (D.primeR (q.map (algebraMap B (Localization.Away s)))) :=
      (algebraMap D.polyRing _).comp
        (MvPolynomial.C.comp ((Ideal.Quotient.mk D.P).comp (algebraMap B (Localization.Away s))))
    have hρ : ∀ m : q.primeCompl, IsUnit (ρ m) := by
      intro m
      refine (IsLocalization.AtPrime.isUnit_to_map_iff _
        (D.primeR (q.map (algebraMap B (Localization.Away s)))) _).mpr fun hm => m.2 ?_
      change MvPolynomial.C (Ideal.Quotient.mk D.P (algebraMap B (Localization.Away s) (m : B))) ∈
        D.primeR (q.map (algebraMap B (Localization.Away s))) at hm
      rw [GenericData.genericPrimeR_mem_iff, MvPolynomial.constantCoeff_C,
        Ideal.mem_quotient_iff_mem hPq] at hm
      have h3 : (m : B) ∈ Ideal.under B (q.map (algebraMap B (Localization.Away s))) := hm
      rw [hcomapq] at h3
      exact h3
    exact generic_infinite_of_ringHom hq.infinite_field
      ((IsLocalRing.residue _).comp (IsLocalization.lift (M := q.primeCompl)
        (S := Localization.AtPrime q) hρ))
  obtain ⟨a, ha, hC8⟩ := excGeneric_exists_not_mem (p := p) (N := d + 2) hRexc
    (D.primeR (q.map (algebraMap B (Localization.Away s)))) zgen hyz hhy hCy hinf F g hg
    (by rw [hinvq]; exact hinvne)
  obtain ⟨t', ht'q, ht'⟩ := D.exists_not_mem_of_not_mem_primeR _ a ha
  obtain ⟨⟨t, ⟨_, n, rfl⟩⟩, et⟩ := IsLocalization.surj (Submonoid.powers s) t'
  have htq : t ∉ q := by
    intro htq
    have h2 : t' * algebraMap B (Localization.Away s) (s ^ n) ∈
        q.map (algebraMap B (Localization.Away s)) := by
      rw [et]
      exact Ideal.mem_map_of_mem _ htq
    rcases hq'.mem_or_mem h2 with h3 | h3
    · exact ht'q h3
    · have hdisj : Disjoint ((Submonoid.powers s : Submonoid B) : Set B) (q : Set B) := by
        rw [Set.disjoint_left]
        rintro _ ⟨m, rfl⟩ hz
        exact hs (‹q.IsPrime›.mem_of_pow_mem m hz)
      have hcomap := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s)
        (Localization.Away s) ‹q.IsPrime› hdisj
      have : s ^ n ∈ q := by
        rw [← hcomap]
        exact h3
      exact hs (‹q.IsPrime›.mem_of_pow_mem n this)
  refine ⟨s * t, fun h => (‹q.IsPrime›.mem_or_mem h).elim hs htq, ?_⟩
  intro z _ hqz hstz hzE _
  have hsz : s ∉ z := fun h => hstz (Ideal.mul_mem_right _ _ h)
  have htz : t ∉ z := fun h => hstz (Ideal.mul_mem_left _ _ h)
  have hz' : (z.map (algebraMap B (Localization.Away s))).IsPrime := generic_away_isPrime s z hsz
  obtain ⟨ez⟩ := generic_away_atPrime_algEquiv (k := k) s z hsz
  have hzE' := generic_eftLocal_of_algEquiv ez hzE
  have hPz : D.P ≤ z.map (algebraMap B (Localization.Away s)) := hPq.trans (Ideal.map_mono hqz)
  have hyz : (D.primeR (z.map (algebraMap B (Localization.Away s)))).IsPrime :=
    D.primeR_isPrime _ hPz
  have hdisjz : Disjoint ((Submonoid.powers s : Submonoid B) : Set B) (z : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ hz
    exact hsz (‹z.IsPrime›.mem_of_pow_mem m hz)
  have hcomapz := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s)
    (Localization.Away s) ‹z.IsPrime› hdisjz
  have haz : a ∉ D.primeR (z.map (algebraMap B (Localization.Away s))) := by
    intro haz
    have h1 := ht' _ hPz haz
    apply htz
    rw [← hcomapz]
    show algebraMap B (Localization.Away s) t ∈ z.map (algebraMap B (Localization.Away s))
    rw [← et]
    exact Ideal.mul_mem_right _ _ h1
  have hdim := GenericData.ringKrullDim_primeR_le D hPh _ hPz hzE'
  have hle1 : excInvAtPrime F g (D.primeR (q.map (algebraMap B (Localization.Away s)))) ≤
      excInvAtPrime F g (D.primeR (z.map (algebraMap B (Localization.Away s)))) := by
    by_contra hlt
    push Not at hlt
    exact haz (hC8 _ hyz (generic_primeR_mono D (Ideal.map_mono hqz)) (by simpa using hdim) hlt)
  have hle2 := GenericData.invAtPrime_le_inv D g hg hB' hPh hA _ hPz hzE' hfin F hF
  have e1 := (congr_ringEquiv g ez.toRingEquiv).2.1
  rw [← hinvq, ← e1]
  exact hle1.trans hle2

end Descent

end LargeCharacteristic.Excellent

end
