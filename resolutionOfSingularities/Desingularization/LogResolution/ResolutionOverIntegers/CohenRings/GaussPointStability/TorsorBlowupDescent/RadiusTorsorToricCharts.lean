import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.NormalizedBlowupLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm
universe u
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ}
  {ee mt : ℕ} {sb : Fin ee → k} {t : Fin mt → k} {ph : k →+* k}

theorem away_away_eq_away_mul {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {d s : K} (hd : d ∈ A) (hd0 : d ≠ 0) (hs0 : s ≠ 0)
    {N : ℕ} (hN : d ^ N * s ∈ A) : away (away A d) s = away A (d * (d ^ N * s)) := by
  have ha : d * (d ^ N * s) ∈ A := A.mul_mem hd hN
  have ha0 : d * (d ^ N * s) ≠ 0 := mul_ne_zero hd0 (mul_ne_zero (pow_ne_zero _ hd0) hs0)
  apply le_antisymm
  · refine Algebra.adjoin_le (Set.union_subset (fun x hx => ?_) ?_)
    · obtain ⟨n, hn⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hd hd0).1 hx
      refine (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff ha ha0).2 ⟨n, ?_⟩
      rw [show (d * (d ^ N * s)) ^ n * x = (d ^ N * s) ^ n * (d ^ n * x) by ring]
      exact A.mul_mem (A.pow_mem hN n) hn
    · rintro x rfl
      refine (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff ha ha0).2 ⟨1, ?_⟩
      rw [show (d * (d ^ N * s)) ^ 1 * s⁻¹ = d * d ^ N by field_simp]
      exact A.mul_mem hd (A.pow_mem hd N)
  · refine Algebra.adjoin_le (Set.union_subset (fun x hx => ?_) ?_)
    · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ s (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A d hx)
    · rintro x rfl
      have h1 : d⁻¹ ∈ away (away A d) s := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ s (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away A d)
      have h2 : s⁻¹ ∈ away (away A d) s := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away _ s
      rw [show (d * (d ^ N * s))⁻¹ = d⁻¹ * (d⁻¹ ^ N * s⁻¹) by rw [mul_inv, mul_inv, inv_pow]]
      exact Subalgebra.mul_mem _ h1 (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h1 N) h2)

theorem exists_away_subalgebraToricChart_of_principal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal k) (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k))
    {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A R : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hRA : R ∈ spec A)
    {g : K} (hgR : g ∈ R) {P : Set K} (hP : P = spanIn R {g}) (hpg : (p : K) ∈ P) (htg : ∀ i, algebraMap k K (t i) ∈ P)
    (h1 : (1 : K) ∉ P) (C : LogCoordinates R P) :
    ∃ s ∈ A, IsUnitIn R s ∧ ∃ α : Fin C.r → ℤ, Nonempty (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p (away A s) C.Q C.e α) ∧
      P = spanIn R {unitMonomial C.e α} := by
  classical
  subst hP
  have hloc := (hB.spec_iff.1 hRA).2
  obtain ⟨rp, hrpR, hpr⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 hpg
  choose rt hrtR hrt using fun i => (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 (htg i)
  obtain ⟨d, hdA, hdU, hsub⟩ := exists_isUnitIn_subset_away hB hloc (insert g (insert rp (Finset.univ.image rt))) (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hx
    rcases hx with rfl | rfl | ⟨i, -, rfl⟩
    exacts [hgR, hrpR, hrtR i])
  have hgA₀ : g ∈ away A d := hsub (by simp)
  have hrA₀ : rp ∈ away A d := hsub (by simp)
  have htA₀ : ∀ i, rt i ∈ away A d := fun i => hsub (by simp)
  obtain ⟨hA₀, hspec₀⟩ := hB.away_chart hA hdA hdU.2.1
  have hRA₀ : R ∈ spec (away A d) := by rw [hspec₀]; exact ⟨hRA, hdU⟩
  obtain ⟨s, hsA, hsU, α, ⟨T₀, -⟩, hprin⟩ := hE p κ red ee mt sb t ph hW0 K (fun R'' => spanIn R'' {g}) (away A d) R {g} hpu hA₀ hRA₀
    (Set.finite_singleton g) ⟨Set.singleton_subset_iff.2 hgA₀, fun _ _ => rfl⟩
    (fun R'' hR'' => (MinimalExponents.mem_spanIn_singleton_iff (R := R'')).2 ⟨rp, (hB.spec_iff.1 hR'').2.1 hrA₀, hpr⟩)
    (fun R'' hR'' i => (MinimalExponents.mem_spanIn_singleton_iff (R := R'')).2 ⟨rt i, (hB.spec_iff.1 hR'').2.1 (htA₀ i), hrt i⟩)
    h1 ⟨g, rfl⟩ C
  obtain ⟨hA₁, hspec₁⟩ := hB.away_chart hA₀ hsA hsU.2.1
  have hRA₁ : R ∈ spec (away (away A d) s) := by rw [hspec₁]; exact ⟨hRA₀, hsU⟩
  obtain ⟨N, hN⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hdA hdU.2.1).1 hsA
  have he := away_away_eq_away_mul hdA hdU.2.1 hsU.2.1 hN
  refine ⟨d * (d ^ N * s), A.mul_mem hdA hN, ?_, α, ⟨he ▸ T₀⟩, hprin R hRA₁⟩
  refine ⟨R.mul_mem hdU.1 (R.mul_mem (R.pow_mem hdU.1 N) hsU.1),
    mul_ne_zero hdU.2.1 (mul_ne_zero (pow_ne_zero _ hdU.2.1) hsU.2.1), ?_⟩
  rw [mul_inv, mul_inv, ← inv_pow]
  exact R.mul_mem hdU.2.2 (R.mul_mem (R.pow_mem hdU.2.2 N) hsU.2.2)

theorem isLocalToricForm_of_subalgebraToricChart (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k) (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k))
    {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A' A₁ B₀ : Subalgebra k K} {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p A' Q e α) (hA' : A' = Algebra.adjoin k ((A₁ : Set K) ∪ {f | ∃ q ∈ Q, f = unitMonomial e q}))
    (hA₁B : A₁ ≤ B₀) {π' : IdealSheaf k K} {R' : Subalgebra k K} (hR' : R' ∈ spec A')
    (hπ' : π' R' = spanIn R' {unitMonomial e α}) : IsLocalToricForm B₀ (Set.range fun i => (e i : K)) π' R' := by
  obtain ⟨P, hP, rfl⟩ := hR'
  have hA'R : A' ≤ localizationAt A' P := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hA'C : A' ≤ adjoinLaurentMonomials B₀ (Set.range fun i => (e i : K)) (localizationAt A' P) := by
    intro x hx
    rw [hA'] at hx
    refine (Algebra.adjoin_le (Set.union_subset ?_ ?_)) hx
    · intro a ha
      exact Algebra.subset_adjoin (Or.inl (hA₁B ha))
    · rintro _ ⟨q, hq, rfl⟩
      refine Algebra.subset_adjoin (Or.inr ⟨unitMonomial_mem_laurentMonomials e q, hA'R ?_⟩)
      rw [hA']; exact Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
  refine ⟨fun f hf => ?_, fun m hm => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := (LaurentAdjoin.mem_localizationAt_iff hP).1 hf
    exact ⟨a, hA'C a.2, b, hA'C b.2, LaurentAdjoin.isUnitIn_localizationAt_of_not_mem hb, rfl⟩
  · obtain ⟨hmR, hm0, hmrad⟩ := hm
    have hmem : unitMonomial e α ∈ π' (localizationAt A' P) := by
      rw [hπ']; exact Submodule.subset_span rfl
    obtain ⟨-, n, hn⟩ := hmrad hmem
    obtain ⟨c, hce⟩ := Submodule.mem_span_singleton.1 hn
    have hdiv : unitMonomial e (n • α) / m ∈ localizationAt A' P := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.unitMonomial_nsmul, ← hce]
      rw [Submonoid.smul_def, smul_eq_mul, mul_div_assoc, div_self hm0, mul_one]; exact c.2
    obtain ⟨q, -, u, hu, rfl⟩ := (hM p κ red ee mt sb t ph hW0 K A' Q e α hpu T (localizationAt A' P) ⟨P, hP, rfl⟩).2.2.1
      m hmR hm0 ⟨n, hdiv⟩
    exact ⟨u, unitMonomial e q, hu, unitMonomial_mem_laurentMonomials e q, rfl⟩

theorem isLocalToricForm_radiusTorsorChart (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal k) (hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange k)
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular k) (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k) (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k))
    {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A R : Subalgebra k K}
    (hRA : R ∈ spec A) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {g : K} (hgR : g ∈ R)
    (hpg : (p : K) ∈ spanIn R {g}) (htg : ∀ i, algebraMap k K (t i) ∈ spanIn R {g}) (C : LogCoordinates R (spanIn R {g})) (hgn : ¬ IsUnitIn R g)
    {m₁ m₂ : K} (hm₁ : m₁ ∈ R) (hm₁0 : m₁ ≠ 0) (hm₁g : spanIn R {g} ⊆ radicalIn R {m₁})
    (hm₂ : m₂ ∈ R) (hm₂0 : m₂ ≠ 0) (hm₂g : spanIn R {g} ⊆ radicalIn R {m₂}) {r : ℕ} (hr : 0 < r)
    {K' : Type u} [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] {T : K'}
    (htr : Transcendental K T) (hadj : IntermediateField.adjoin K {T} = ⊤) {R' : Subalgebra k K'}
    (hR' : R' ∈ spec (radiusTorsorChart A m₁ m₂ r T)) (hdom : Dominates (comapBase R') R)
    {πR : IdealSheaf k K} (hπR : πR R = spanIn R {g}) {π' : IdealSheaf k K'} (hπ' : π' R' = spanIn R' {algebraMap K K' g}) :
    IsChartPoint R' ∧ Nonempty (LogCoordinates R' (spanIn R' {algebraMap K K' g})) ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm (R.map (IsScalarTower.toAlgHom k K K')) (algebraMap K K' '' boundaryMonoid πR R ∪ {T}) π' R' := by
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  have hloc := (hB.spec_iff.1 hRA).2
  obtain ⟨a₁, ha₁, w₁, hw₁, hm₁e⟩ := C.mono m₁ hm₁ hm₁0 hm₁g
  obtain ⟨a₂, ha₂, w₂, hw₂, hm₂e⟩ := C.mono m₂ hm₂ hm₂0 hm₂g
  change m₁ = w₁ * unitMonomial C.e a₁ at hm₁e
  change m₂ = w₂ * unitMonomial C.e a₂ at hm₂e
  obtain ⟨rp, hrpR, hpr⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 hpg
  have hwU : IsUnitIn R (w₂ / w₁) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_div hw₂ hw₁
  classical
  obtain ⟨d, hdA, hdU, hsub⟩ := exists_isUnitIn_subset_away hB hloc {g, rp, w₂ / w₁, (w₂ / w₁)⁻¹} (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hgR, hrpR, hwU.1, hwU.2.2])
  have hgA₀ : g ∈ away A d := hsub (by simp)
  have hrA₀ : rp ∈ away A d := hsub (by simp)
  have hwA₀ : w₂ / w₁ ∈ away A d := hsub (by simp)
  have hw'A₀ : (w₂ / w₁)⁻¹ ∈ away A d := hsub (by simp)
  obtain ⟨hA₀, hspec₀⟩ := hB.away_chart hA hdA hdU.2.1
  have hRA₀ : R ∈ spec (away A d) := by rw [hspec₀]; exact ⟨hRA, hdU⟩
  let π : IdealSheaf k K := fun R'' => spanIn R'' {g}
  have hpπ : ∀ R'' ∈ spec (away A d), (p : K) ∈ π R'' := by
    intro R'' hR''
    have hle : away A d ≤ R'' := (hB.spec_iff.1 hR'').2.1
    exact (MinimalExponents.mem_spanIn_singleton_iff (R := R'')).2 ⟨rp, hle hrA₀, hpr⟩
  have h1 : (1 : K) ∉ π R := fun h => hgn (isUnitIn_of_one_mem_radicalIn hgR (one_mem_radicalIn_of_one_mem_spanIn h))
  obtain ⟨s, hsA, hsU, α, ⟨T₀⟩, hsp0⟩ := exists_away_subalgebraToricChart_of_principal hB hE hW0 hpu hA₀ hRA₀ hgR rfl hpg htg h1 C
  obtain ⟨hA₁, hspec₁⟩ := hB.away_chart hA₀ hsA hsU.2.1
  set A₁ := away (away A d) s with hA₁def
  have hRA₁ : R ∈ spec A₁ := by rw [hspec₁]; exact ⟨hRA₀, hsU⟩
  have hloc₁ := (hB.spec_iff.1 hRA₁).2
  have hAA₁ : A ≤ A₁ := (AwayLocalization.le_away A d).trans (AwayLocalization.le_away _ s)
  have hwA₁ : w₂ / w₁ ∈ A₁ := AwayLocalization.le_away _ s hwA₀
  have hw'A₁ : (w₂ / w₁)⁻¹ ∈ A₁ := AwayLocalization.le_away _ s hw'A₀
  have hmem : ∀ a ∈ C.Q, unitMonomial C.e a ∈ A₁ := fun a ha => T₀.emem a ha
  have hαR : unitMonomial C.e α ∈ R := hloc₁.1 (hmem α T₀.αint.1)
  have hsp : spanIn R {g} = spanIn R {unitMonomial C.e α} := hsp0
  obtain ⟨u₁, hu₁, hgu⟩ : ∃ u₁ ∈ R, g = u₁ * unitMonomial C.e α := by
    have : g ∈ spanIn R {g} := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul g).symm⟩
    rw [hsp] at this; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 this
  obtain ⟨u₂, hu₂, hαu⟩ : ∃ u₂ ∈ R, unitMonomial C.e α = u₂ * g := by
    have : unitMonomial C.e α ∈ spanIn R {unitMonomial C.e α} :=
      (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul _).symm⟩
    rw [← hsp] at this; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 this
  have hg0 : g ≠ 0 := by
    intro h0; exact unitMonomial_ne_zero C.e α (by rw [hαu, h0, mul_zero])
  have hu12 : u₁ * u₂ = 1 := by
    have : g = (u₁ * u₂) * g := by rw [mul_assoc, ← hαu, ← hgu]
    exact mul_right_cancel₀ hg0 (this.symm.trans (one_mul g).symm)
  have huU : IsUnitIn R u₁ := ⟨hu₁, left_ne_zero_of_mul_eq_one hu12,
    by rw [inv_eq_of_mul_eq_one_right hu12]; exact hu₂⟩
  have hαn : ¬ IsUnitIn R (unitMonomial C.e α) := fun hU => hgn (by rw [hgu]; exact LogRegularLocus.isUnitIn_mul huU hU)
  have hT0 : T ≠ 0 := CubeVariety.ne_zero_of_transcendental htr
  set Tu : K'ˣ := Units.mk0 T hT0 with hTu
  have hTuv : (Tu : K') = T := rfl
  set v : Fin (C.r + 1) → ℤ := r • lastBasisVector C.r - extendByZero C.r (a₁ - a₂) with hv
  set A' := Algebra.adjoin k (((mapToExtensionField (K' := K') A₁ : Subalgebra k K') : Set K') ∪
    {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid C.Q v), f = unitMonomial (cubeMonomials C.e Tu) q}) with hA'def
  obtain ⟨hA'ch, ⟨T'⟩, hnorm⟩ := hToricBaseChange p κ red ee mt sb t ph hW0 K A₁ C.Q C.e α hpu hA₁ T₀ 1 K' (fun _ => Tu)
    (by rw [algebraicIndependent_unique_type_iff]; exact htr)
    (by
      have : (Set.range fun _ : Fin 1 => ((Tu : K'ˣ) : K')) = {T} := by
        ext x; simp [hTuv, eq_comm]
      rw [this, hadj])
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid C.Q v)) (isToric_saturation_adjoinLineMonoid T₀.toric T₀.αint hr (a₁ - a₂)) (fun q hq => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ (extendByZero_mem_adjoinLineMonoid hq))
    (isInterior_saturation_adjoinLineMonoid T₀.αint v) (cubeMonomials C.e Tu) rfl A' rfl
  have hA'eq := hnorm (adjoinLineMonoid C.Q v) (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _) (fun q hq => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 hq)
  rw [adjoin_line_eq_adjoin_unit_inv hmem hwA₁ hw'A₁ hwU.2.1 Tu v] at hA'eq
  have hukey : algebraMap K K' (w₂ / w₁) * unitMonomial (cubeMonomials C.e Tu) v = algebraMap K K' (m₂ / m₁) * T ^ r := by
    rw [hv, unitMonomial_cubeMonomials_sub_extendByZero, hTuv, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_sub, hm₁e, hm₂e]
    have := unitMonomial_ne_zero C.e a₁; have := unitMonomial_ne_zero C.e a₂; have := hw₁.2.1
    have h1' : algebraMap K K' (unitMonomial C.e a₁) ≠ 0 := by simpa using unitMonomial_ne_zero C.e a₁
    have h2' : algebraMap K K' (unitMonomial C.e a₂) ≠ 0 := by simpa using unitMonomial_ne_zero C.e a₂
    have h3' : algebraMap K K' w₁ ≠ 0 := by simpa using hw₁.2.1
    simp only [map_div₀, map_mul]
    field_simp
  rw [hukey] at hA'eq
  have hN'R' : radiusTorsorChart A m₁ m₂ r T ≤ R' := (hB.spec_iff.1 hR').2.1
  have hRint := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.mem_of_isIntegral_of_mem_spec_normalization hR'
  have hA'R' : A' ≤ R' := by
    rw [hA'eq]
    refine CubeVariety.normalization_le (Algebra.adjoin_le ?_) hRint
    rintro x (hx | hx | hx)
    · obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hdom.1 (hloc₁.1 hz)
    · rw [hx]; exact hN'R' (le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl))))
    · rw [Set.mem_singleton_iff.1 hx]; exact hN'R' (le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr rfl))))
  have hNA' : radiusTorsorChart A m₁ m₂ r T ≤ A' := by
    rw [hA'eq]
    exact RadiusTorsor.normalization_mono (Algebra.adjoin_mono (Set.union_subset_union_left _
      (Subalgebra.map_mono hAA₁)))
  have hR'A' : R' ∈ spec A' := hB.mid hR' hNA' hA'R'
  have hmαR' : algebraMap K K' (unitMonomial C.e α) ∈ R' :=
    hA'R' (Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField (hmem α T₀.αint.1))))
  have hnon : unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0) ∈ nonUnitsIn R' := by
    rw [← extendByZero_eq_append, unitMonomial_cubeMonomials_extendByZero]
    refine ⟨hmαR', fun hU => ?_⟩
    have hd : IsUnitIn (comapBase R') (unitMonomial C.e α) := ⟨hmαR', unitMonomial_ne_zero C.e α, by
      show algebraMap K K' (unitMonomial C.e α)⁻¹ ∈ R'; rw [map_inv₀]; exact hU.2.2⟩
    exact (hdom.2 ⟨hαR, hαn⟩).2 hd
  have hx : unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0) = algebraMap K K' (unitMonomial C.e α) := by
    rw [← extendByZero_eq_append, unitMonomial_cubeMonomials_extendByZero]
  have huR' : IsUnitIn R' (algebraMap K K' u₁) := ⟨hdom.1 huU.1, by simpa using huU.2.1, by
    rw [← map_inv₀]; exact hdom.1 huU.2.2⟩
  have hspan : spanIn R' {algebraMap K K' g} = spanIn R' {algebraMap K K' (unitMonomial C.e α)} := by
    have e1 : algebraMap K K' g = algebraMap K K' u₁ * algebraMap K K' (unitMonomial C.e α) :=
      (congrArg (algebraMap K K') hgu).trans (map_mul _ _ _)
    have e2 : algebraMap K K' (unitMonomial C.e α) = (algebraMap K K' u₁)⁻¹ * algebraMap K K' g := by
      rw [e1, ← mul_assoc, inv_mul_cancel₀ huR'.2.1, one_mul]
    unfold spanIn; congr 1
    apply le_antisymm
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, e1]
      exact Submodule.smul_mem _ (⟨_, huR'.1⟩ : R') (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, e2]
      exact Submodule.smul_mem _ (⟨_, huR'.2.2⟩ : R') (Submodule.subset_span rfl)
  have hπ'α : π' R' = spanIn R' {unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0)} := by rw [hπ', hspan, hx]
  have hML : IsLocalToricForm (R.map (IsScalarTower.toAlgHom k K K')) (Set.range fun i => ((cubeMonomials C.e Tu) i : K')) π' R' :=
    isLocalToricForm_of_subalgebraToricChart hM hW0 hpu T' (A₁ := mapToExtensionField (K' := K') A₁) hA'def (Subalgebra.map_mono hloc₁.1) hR'A' hπ'α
  have hπα : πR R = spanIn R {unitMonomial C.e α} := hπR.trans hsp
  have hmemR : ∀ q ∈ C.Q, unitMonomial C.e q ∈ R := fun q hq => hloc₁.1 (hmem q hq)
  obtain ⟨C'', -⟩ := hG p κ red ee mt sb t ph hW0 K' (fun _ => ({unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0)} : Set K')) A'
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid C.Q v)) (cubeMonomials C.e Tu) (Fin.append α 0) hpu T' (fun _ _ => rfl) R' hR'A' hnon
  rw [hx] at C''
  have hrad : radicalIn R' {algebraMap K K' (unitMonomial C.e α)} = radicalIn R' (spanIn R' {algebraMap K K' g}) := by
    unfold radicalIn; rw [spanIn_spanIn, hspan]
  refine ⟨⟨A', hA'ch, hR'A'⟩, ⟨SncPrincipalization.logCoordOfRadicalEq (Set.singleton_subset_iff.2 hmαR') hrad C''⟩, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm.isLocalToricForm_mono ?_ hML⟩
  rintro _ ⟨i, rfl⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h1 : ((cubeMonomials C.e Tu (Fin.castAdd 1 j) : K'ˣ) : K') = algebraMap K K' (C.e j) := by simp [cubeMonomials]
    dsimp only; rw [h1]
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm.mem_laurentMonomials_of_forall_mem_laurentMonomials (fun y hy => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm.mem_laurentMonomials_of_mem (Or.inl hy))
      (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm.map_mem_laurentMonomials_image (algebraMap K K') (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm.unit_mem_laurentMonomials_boundaryMonoid hmemR C.gen T₀.αint hπα j))
  · have h1 : ((cubeMonomials C.e Tu (Fin.natAdd C.r j) : K'ˣ) : K') = T := by simp [cubeMonomials, hTuv]
    dsimp only; rw [h1]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm.mem_laurentMonomials_of_mem (Or.inr rfl)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LocalToricForm
