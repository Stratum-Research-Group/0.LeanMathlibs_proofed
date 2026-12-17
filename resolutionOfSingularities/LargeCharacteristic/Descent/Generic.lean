import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.Descent.LiftOptimal
import LargeCharacteristic.Descent.Lift
import LargeCharacteristic.Descent.Localize
import LargeCharacteristic.Descent.Completion
import LargeCharacteristic.Descent.GenericRank
import LargeCharacteristic.Descent.GenericSpread
import LargeCharacteristic.Descent.GenericInv
import LargeCharacteristic.LocalInvariant.Multiplicity

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B]

private theorem generic_eftLocal_of_algEquiv {O O' : Type u} [CommRing O] [CommRing O'] [Algebra k O]
    [Algebra k O'] (e : O ≃ₐ[k] O') (hO : EFTLocal k d O) : EFTLocal k d O' := by
  have := hO.isLocalRing
  have := hO.isDomain
  have := hO.essFiniteType
  have : Nontrivial O' := e.injective.nontrivial
  refine ⟨IsLocalRing.of_surjective' (e : O →+* O') e.surjective,
    MulEquiv.isDomain O e.symm.toMulEquiv,
    (Algebra.EssFiniteType.iff_of_algEquiv e).mp inferInstance, ?_, ?_⟩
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

private theorem generic_mu_eq_rank {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B]
    (hB : Algebra.FiniteType k B) (D : GenericData B) [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) {ι : Type u} {b : ι → D.A} (hb : IsPBasis p b) (z : Ideal B)
    [z.IsPrime] (hz : D.P ≤ z) (hzE : EFTLocal k d (Localization.AtPrime z)) :
    mu (Localization.AtPrime z) = D.rank := by
  obtain ⟨f, F, σ, uz, hφ, hw, hx, hred⟩ := D.exists_weightedProjection hB hP hb z hz hzE
  have hrank := D.projectionRank_eq_rank hB hP hb z hz hzE f F σ uz hφ hw hx hred
  have hDD := isClassDD_completion p hzE
  rw [← hrank]
  exact (ClassDD.projectionRank_eq_mu hDD hred).symm

private theorem generic_away_finiteType {B : Type u} [CommRing B] [Algebra k B] (hB : Algebra.FiniteType k B)
    (s : B) : Algebra.FiniteType k (Localization.Away s) := by
  have : Algebra.FinitePresentation B (Localization.Away s) :=
    IsLocalization.Away.finitePresentation s
  exact Algebra.FiniteType.trans hB inferInstance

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

theorem generic_mu_le (g : Gauge (d + 2)) (hg : g.Good p) (hB : Algebra.FiniteType k B)
    (q : Ideal B) [q.IsPrime] (hq : EFTLocal k d (Localization.AtPrime q))
    (hdesc : DescentAt g (Localization.AtPrime q)) :
    ∃ s : B, s ∉ q ∧ ∀ (z : Ideal B) [z.IsPrime], q ≤ z → s ∉ z →
      EFTLocal k d (Localization.AtPrime z) →
        mu (Localization.AtPrime z) ≤ mu (Localization.AtPrime q) := by
  obtain ⟨s, hs, D, hdom, hPp, hPh, hPq, -, -, ⟨ι, b, Z, hb, -, -, -⟩, -⟩ :=
    exists_genericData g hg hB q hq hdesc
  refine ⟨s, hs, fun z _ hqz hsz hzE => ?_⟩
  have hB' := generic_away_finiteType hB s
  have := hPp
  have := hdom
  have : (z.map (algebraMap B (Localization.Away s))).IsPrime := generic_away_isPrime s z hsz
  have : (q.map (algebraMap B (Localization.Away s))).IsPrime := generic_away_isPrime s q hs
  obtain ⟨ez⟩ := generic_away_atPrime_algEquiv (k := k) s z hsz
  obtain ⟨eq⟩ := generic_away_atPrime_algEquiv (k := k) s q hs
  have h1 := generic_mu_eq_rank hB' D hPh hb (z.map (algebraMap B (Localization.Away s)))
    (hPq.trans (Ideal.map_mono hqz)) (generic_eftLocal_of_algEquiv ez hzE)
  have h2 := generic_mu_eq_rank hB' D hPh hb (q.map (algebraMap B (Localization.Away s))) hPq
    (generic_eftLocal_of_algEquiv eq hq)
  have e1 := (congr_ringEquiv g ez.toRingEquiv).1
  have e2 := (congr_ringEquiv g eq.toRingEquiv).1
  omega

theorem generic_inv_ge (g : Gauge (d + 2)) (hg : g.Good p) (hB : Algebra.FiniteType k B)
    (q : Ideal B) [q.IsPrime] (hq : EFTLocal k d (Localization.AtPrime q))
    (hdesc : DescentAt g (Localization.AtPrime q)) :
    ∃ s : B, s ∉ q ∧ ∀ (z : Ideal B) [z.IsPrime], q ≤ z → s ∉ z →
      EFTLocal k d (Localization.AtPrime z) →
        mu (Localization.AtPrime z) = mu (Localization.AtPrime q) →
          inv g (Localization.AtPrime q) ≤ inv g (Localization.AtPrime z) := by
  classical
  obtain ⟨s, hs, D, hdom, hPp, hPh, hPq, hμ, hnorm, ⟨ι, b, Z, hb, hZfin, hZ, hC⟩, f, u, hlift⟩ :=
    exists_genericData g hg hB q hq hdesc
  have hB' := generic_away_finiteType hB s
  have := hPp
  have := hdom
  have : CharP D.A p := charP_of_injective_algebraMap (algebraMap k D.A).injective p
  have hq' : (q.map (algebraMap B (Localization.Away s))).IsPrime := generic_away_isPrime s q hs
  obtain ⟨eq⟩ := generic_away_atPrime_algEquiv (k := k) s q hs
  have hqE' := generic_eftLocal_of_algEquiv eq hq
  have hrank : D.rank = mu (Localization.AtPrime q) := by
    rw [← generic_mu_eq_rank hB' D hPh hb (q.map (algebraMap B (Localization.Away s))) hPq hqE']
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
  have hinvq := D.invAtPrime_eq_inv g hg hB' hPh hb (q.map (algebraMap B (Localization.Away s))) hPq
    (O := Localization.AtPrime q) hq hμ ⟨f, u, hlift⟩ hfin F hF
  have hinvne : inv g (Localization.AtPrime q) ≠ ⊤ := by
    rw [← psi_eq_inv_of_lift g hg hq hdesc _ _ u _ hlift]
    exact ENNReal.ofReal_ne_top
  obtain ⟨a, ha, hC8⟩ := gen_exists_not_mem (N := d + 2) (D.polyBasis_isPBasis hb)
    (Sum.inl '' Z ∪ Set.range Sum.inr) ((hZfin.image _).union (Set.finite_range _))
    (D.primeR (q.map (algebraMap B (Localization.Away s))))
    (D.primeR_eq_span _ hZ) (D.primeR_quotient_isPBasis _ hZ hC) F g hg (by rw [hinvq]; exact hinvne)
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
  have hdim := D.ringKrullDim_primeR_le hB' hPh _ hPz hzE'
  have hle1 : invAtPrime p (D.polyBasis b) (D.primeR (q.map (algebraMap B (Localization.Away s)))) F g ≤
      invAtPrime p (D.polyBasis b) (D.primeR (z.map (algebraMap B (Localization.Away s)))) F g := by
    by_contra hlt
    push Not at hlt
    exact haz (hC8 _ hyz (generic_primeR_mono D (Ideal.map_mono hqz)) (by simpa using hdim) hlt)
  have hle2 := D.invAtPrime_le_inv g hg hB' hPh hb _ hPz hzE' hfin F hF
  have e1 := (congr_ringEquiv g ez.toRingEquiv).2.1
  rw [← hinvq, ← e1]
  exact hle1.trans hle2

end Descent

end LargeCharacteristic

end
