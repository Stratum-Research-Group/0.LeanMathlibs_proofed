import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.DoubleChartFromZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedLocalizationOfDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.AdaptedZariskiChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX torusWeight extendWeight IsBoundaryConnected HasHomogeneousPrincipalNeighbourhoods adjoinInverse)
universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem IsDoubleChartLocalization.isFromZariskiChart {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field κ] [Field Kb]
    [Algebra κ Kb] {D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} {θ : D.S →+* D'.S} {h : D.S} {g : D.R} {gb : D.Rb}
    (L : IsDoubleChartLocalization D D' θ h g gb) (hg : (g : K) ≠ 0) {π : IdealSheaf Λ K} {U : PointSpace Λ K} {zh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U}
    (H : D.IsFromZariskiChart zh ∧ zh.A ≤ D.R) : D'.IsFromZariskiChart zh ∧ zh.A ≤ D'.R := by
  obtain ⟨⟨σ, Φ, h1, h2, h3, h4, h5, h6⟩, hle⟩ := H
  obtain ⟨hn, hx, hco⟩ := L.co
  refine ⟨⟨(finCongr hn.symm).trans σ, θ.comp Φ, fun l => ?_, fun l => ?_, fun l => ?_, fun l hl => ?_,
    fun a x s₀ hxa hs => ?_, fun R hR => h6 ?_⟩, hle.trans L.affineRing_le⟩
  · exact (hx (Fin.cast hn.symm l)).trans (h1 _)
  · exact ((hco (Fin.cast hn.symm l)).2.1).trans (h2 _)
  · exact (congrArg θ (h3 (Fin.cast hn.symm l))).trans (hco (Fin.cast hn.symm l)).1.symm
  · exact ((hco (Fin.cast hn.symm l)).2.2.1).trans (h4 _ ((hx (Fin.cast hn.symm l)).1 hl))
  · exact L.ι ⟨a, hle a.2⟩ x _ hxa (h5 a ⟨a, hle a.2⟩ s₀ rfl hs).symm
  · rw [L.hR] at hR
    exact (AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away g.2 hg hR).1

theorem existsGradedDoubleChart_of_base_of_localization (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hBase : ExistsBaseDoubleChartFromZariskiChart Λ hB) (hSh : ExistsGradedLocalizationOfDoubleChart Λ hB) :
    ExistsGradedDoubleChartFromZariskiChart Λ hB := by
  intro K₃ _ _ _ Kb _ _ _ jj r F₃ Fb AA AAb α X Xb eκ hIn zh hZH hco g hb l hgl hbl hg0 hb0 heq hzh hbd
  obtain ⟨D, hD, hF⟩ := hBase K₃ Kb jj r F₃ Fb AA AAb α X Xb eκ hIn zh hZH hco g hb l hgl hbl hg0 hb0 heq hzh
  obtain ⟨D', ⟨θ, h, g', gb', hg', L⟩, H⟩ :=
    hSh K₃ Kb jj r F₃ Fb AA AAb α X Xb eκ hIn g hb l hgl hbl hg0 hb0 heq D hD hbd
  exact ⟨D', L.isFromZariskiChart hg' ⟨hF, hD.2.1 ▸ hzh⟩, H⟩

theorem exists_doubleChart_cover_of_isAdaptedBoundaryCover (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hHN : HasHomogeneousPrincipalNeighbourhoods.{u} Λ) (hHNb : HasHomogeneousPrincipalNeighbourhoods.{u} κ)
    (hDC : ExistsGradedDoubleChartFromZariskiChart Λ hB)
    {K₃ : Type u} [Field K₃] [Algebra Λ K₃] [FaithfulSMul Λ K₃] {Kb : Type u} [Field Kb] [Algebra κ Kb]
    [FaithfulSMul κ Kb] {jj r : ℕ} {F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)} {Fb : EquivariantBoundaryVariety κ Kb (jj + r)} {AA : Subalgebra Λ K₃}
    {AAb : Subalgebra κ Kb} {α : Fin r → ℕ} {X : Fin r → AA} {Xb : Fin r → AAb}
    {eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i}}
    (hIn : IsTiltedAffinePair (p := p) red t F₃ Fb AA AAb α X Xb eκ) (ZC : Set (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X))
    (hZC : IsAdaptedBoundaryCover F₃ AA α (fun i => ((X i : AA) : K₃)) ZC) :
    (∀ zh ∈ ZC, ∀ R ∈ spec zh.A, (1 : K₃) ∉ pullback F₃.X F₃.π R → ∀ O' : PointSpace Λ K₃, IsOpenSubspace O' F₃.X →
      F₃.G.IsCoveredByHomogeneousCharts O' → R ∈ O' → ∃ D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K₃ κ Kb, (D.IsFromZariskiChart zh ∧ zh.A ≤ D.R) ∧ R ∈ spec D.R ∧
        spec D.R ⊆ O' ∧ IsGradedDoubleChartOfTilt F₃ Fb AA AAb α X Xb eκ D) ∧
    (∀ Rb ∈ Fb.X, (1 : Kb) ∉ pullback Fb.X Fb.π Rb → ∀ Ob : PointSpace κ Kb, IsOpenSubspace Ob Fb.X → Fb.G.IsCoveredByHomogeneousCharts Ob → Rb ∈ Ob →
      ∃ zh ∈ ZC, ∃ D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K₃ κ Kb, (D.IsFromZariskiChart zh ∧ zh.A ≤ D.R) ∧ Rb ∈ spec D.Rb ∧ spec D.Rb ⊆ Ob ∧
        IsGradedDoubleChartOfTilt F₃ Fb AA AAb α X Xb eκ D) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := id hIn
  have hcx : (((∏ i, X i ^ α i : AA)) : K₃) = ∏ i, ((X i : AA) : K₃) ^ α i := by push_cast; rfl
  have hcxb : (((∏ i, Xb i ^ α i : AAb)) : Kb) = ∏ i, ((Xb i : AAb) : Kb) ^ α i := by push_cast; rfl
  have bdA : ∀ R ∈ F₃.X, (1 : K₃) ∉ pullback F₃.X F₃.π R →
      (1 : K₃) ∉ spanIn R {(((∏ i, X i ^ α i : AA)) : K₃)} := by
    intro R hR hbd
    rwa [hcx, ← h8 R hR]
  have bdB : ∀ Rb ∈ Fb.X, (1 : Kb) ∉ pullback Fb.X Fb.π Rb →
      (1 : Kb) ∉ spanIn Rb {(((∏ i, Xb i ^ α i : AAb)) : Kb)} := by
    intro R hR hbd
    rwa [hcxb, ← h15 R hR]
  refine ⟨?_, ?_⟩
  · intro zh hz R hRzh hbd O' hO' hInv hRO
    have hR : R ∈ F₃.X := zh.sub hRzh
    have hRA : R ∈ spec AA := by rw [← h2]; exact hR
    have hAR : AA ≤ R := NormalAffineChart.le_of_mem_spec hRA
    obtain ⟨hZH, hco⟩ := hZC.1 zh hz
    have hzsub : spec zh.A ⊆ spec AA := by rw [← h2]; exact zh.sub
    obtain ⟨h₂, l₂, h₂A, h₂pc, h₂0, h₂inv, hzh⟩ := hHN K₃ (jj + r) F₃.G AA zh.A R h1 h5 zh.chart hZH.1 hzsub hRzh
    obtain ⟨A', hA'c, hA'i, hRA', hA'O⟩ := hInv R hRO
    have hA'sub : spec A' ⊆ spec AA := fun x hx => by rw [← h2]; exact hO'.1 (hA'O hx)
    obtain ⟨h₁, l₁, h₁A, h₁pc, h₁0, h₁inv, hA'g⟩ := hHN K₃ (jj + r) F₃.G AA A' R h1 h5 hA'c hA'i hA'sub hRA'
    let g : AA := ⟨h₁, h₁A⟩ * ⟨h₂, h₂A⟩
    have hgc : (g : K₃) = h₁ * h₂ := rfl
    have hgU : IsUnitIn R (g : K₃) := NormalAffineChart.IsUnitIn.mul ⟨hAR h₁A, h₁0, h₁inv⟩ ⟨hAR h₂A, h₂0, h₂inv⟩
    have hg0 : h₁ * h₂ ≠ 0 := by rw [← hgc]; exact hgU.2.1
    have hgpc : (g : K₃) ∈ F₃.G.pc (l₁ + l₂) := F₃.G.mul _ _ _ _ h₁pc h₂pc
    obtain ⟨b, hbpc, hbeq⟩ := h19 (l₁ + l₂) g hgpc
    have hmkg : Ideal.Quotient.mk (Ideal.span {∏ i, X i ^ α i}) g ≠ 0 := quotient_mk_ne_zero_of_isUnitIn hAR hgU (bdA R hR hbd)
    have hmkb : Ideal.Quotient.mk (Ideal.span {∏ i, Xb i ^ α i}) b ≠ 0 := by
      rw [← hbeq]; exact (map_ne_zero_iff eκ eκ.injective).2 hmkg
    have hb0 : (b : Kb) ≠ 0 := by
      intro h
      apply hmkb
      have hb' : b = 0 := by exact_mod_cast h
      rw [hb', map_zero]
    have hRaway : R ∈ spec (adjoinInverse AA (g : K₃)) := AwayLocalization.mem_spec_away_of_isUnitIn g.2 hgU.2.1 hRA hgU
    have hzhg : (zh.A : Set K₃) ⊆ adjoinInverse AA (g : K₃) := fun x hx => adjoinInverse_le_mul_left h₁A hg0 (hzh hx)
    obtain ⟨D, hFr, hT, hDR, -, hRin, -⟩ := hDC K₃ Kb jj r F₃ Fb AA AAb α X Xb eκ hIn zh hZH hco g b (l₁ + l₂)
      hgpc hbpc hgU.2.1 hb0 hbeq hzhg ⟨R, hRaway, hbd⟩
    refine ⟨D, hFr, hRin R hRaway hbd, fun R'' hR'' => hA'O ?_, hT⟩
    obtain ⟨hR''A, hR''u⟩ := AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away g.2 hgU.2.1 (hDR hR'')
    have hle : A' ≤ R'' := fun x hx => AwayLocalization.away_le (NormalAffineChart.le_of_mem_spec hR''A) hR''u.2.2
      (adjoinInverse_le_mul_right h₂A hg0 (hA'g hx))
    exact mem_spec_of_le_of_spec_subset hA'sub hR''A hle
  · intro Rb hRb hbd Ob hOb hInvb hRbO
    have hRbA : Rb ∈ spec AAb := by rw [← h11]; exact hRb
    have hARb : AAb ≤ Rb := NormalAffineChart.le_of_mem_spec hRbA
    obtain ⟨Qb, hQb, hRbQ⟩ := id hRbA
    have hxQb : (∏ i, Xb i ^ α i : AAb) ∈ Qb := by
      by_contra hn
      have hu : IsUnitIn (localizationAt AAb Qb) (((∏ i, Xb i ^ α i : AAb)) : Kb) := not_not.1 ((NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hQb _).not.1 hn)
      rw [← hRbQ] at hu
      exact bdB Rb hRb hbd (one_mem_spanIn_of_isUnitIn hu)
    have hkerb : Ideal.span {(∏ i, Xb i ^ α i : AAb)} ≤ Qb := (Ideal.span_singleton_le_iff_mem _).2 hxQb
    let Qbar : Ideal (AAb ⧸ Ideal.span {(∏ i, Xb i ^ α i : AAb)}) := Qb.map (Ideal.Quotient.mk _)
    have hQbarP : Qbar.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hkerb)
    have memQbar : ∀ y : AAb, Ideal.Quotient.mk _ y ∈ Qbar ↔ y ∈ Qb := fun y => Ideal.mem_quotient_iff_mem hkerb
    let Q : Ideal AA := (Qbar.comap (eκ : _ →+* _)).comap (Ideal.Quotient.mk (Ideal.span {∏ i, X i ^ α i}))
    have hQP : Q.IsPrime := Ideal.comap_isPrime _ _
    have memQ : ∀ a : AA, a ∈ Q ↔ eκ (Ideal.Quotient.mk _ a) ∈ Qbar := fun a => Iff.rfl
    have hRA : localizationAt AA Q ∈ spec AA := ⟨Q, hQP, rfl⟩
    have hR : localizationAt AA Q ∈ F₃.X := by rw [h2]; exact hRA
    have hAR : AA ≤ localizationAt AA Q := NormalAffineChart.le_of_mem_spec hRA
    have hxQ : (∏ i, X i ^ α i : AA) ∈ Q := by
      rw [memQ, Ideal.Quotient.mk_singleton_self, map_zero]; exact Qbar.zero_mem
    have hbdR : (1 : K₃) ∉ pullback F₃.X F₃.π (localizationAt AA Q) := by
      rw [h8 _ hR, ← hcx]
      exact fun h => (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hQP _).1 hxQ (isUnitIn_of_one_mem_spanIn (hAR (∏ i, X i ^ α i : AA).2) h)
    obtain ⟨zh, hz, hRzh⟩ := hZC.2 _ hR hbdR
    obtain ⟨hZH, hco⟩ := hZC.1 zh hz
    have hzsub : spec zh.A ⊆ spec AA := by rw [← h2]; exact zh.sub
    obtain ⟨h₂, l₂, h₂A, h₂pc, h₂0, h₂inv, hzh⟩ := hHN K₃ (jj + r) F₃.G AA zh.A _ h1 h5 zh.chart hZH.1 hzsub hRzh
    have hU₂ : IsUnitIn (localizationAt AA Q) h₂ := ⟨hAR h₂A, h₂0, h₂inv⟩
    have h₂nQ : (⟨h₂, h₂A⟩ : AA) ∉ Q := fun h => (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hQP _).1 h hU₂
    obtain ⟨Ab', hAbc, hAbi, hRbAb', hAbO⟩ := hInvb Rb hRbO
    have hAbsub : spec Ab' ⊆ spec AAb := fun x hx => by rw [← h11]; exact hOb.1 (hAbO hx)
    obtain ⟨hb₁, l₁, hb₁A, hb₁pc, hb₁0, hb₁inv, hAbg⟩ :=
      hHNb Kb (jj + r) Fb.G AAb Ab' Rb h10 h13 hAbc hAbi hAbsub hRbAb'
    have hUb₁ : IsUnitIn Rb hb₁ := ⟨hARb hb₁A, hb₁0, hb₁inv⟩
    obtain ⟨a₁, ha₁pc, ha₁eq⟩ := h20 l₁ ⟨hb₁, hb₁A⟩ hb₁pc
    obtain ⟨b₂, hb₂pc, hb₂eq⟩ := h19 l₂ ⟨h₂, h₂A⟩ h₂pc
    have hmkb₁ : Ideal.Quotient.mk (Ideal.span {∏ i, Xb i ^ α i}) (⟨hb₁, hb₁A⟩ : AAb) ≠ 0 :=
      quotient_mk_ne_zero_of_isUnitIn hARb hUb₁ (bdB Rb hRb hbd)
    have ha₁0 : (a₁ : K₃) ≠ 0 := by
      intro h
      apply hmkb₁
      rw [← ha₁eq]
      have ha' : a₁ = 0 := by exact_mod_cast h
      rw [ha', map_zero, map_zero]
    have hmkh₂ : Ideal.Quotient.mk (Ideal.span {∏ i, X i ^ α i}) (⟨h₂, h₂A⟩ : AA) ≠ 0 :=
      quotient_mk_ne_zero_of_isUnitIn hAR hU₂ (bdA _ hR hbdR)
    have hmkb₂ : Ideal.Quotient.mk (Ideal.span {∏ i, Xb i ^ α i}) b₂ ≠ 0 := by
      rw [← hb₂eq]; exact (map_ne_zero_iff eκ eκ.injective).2 hmkh₂
    have hb₂0 : (b₂ : Kb) ≠ 0 := by
      intro h
      apply hmkb₂
      have hb' : b₂ = 0 := by exact_mod_cast h
      rw [hb', map_zero]
    have hb₂nQ : b₂ ∉ Qb := by
      intro h
      have h' := (memQbar b₂).2 h
      rw [← hb₂eq] at h'
      exact h₂nQ ((memQ _).2 h')
    have hUb₂ : IsUnitIn Rb (b₂ : Kb) := by
      by_contra hn
      rw [hRbQ] at hn
      exact hb₂nQ ((NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hQb b₂).2 hn)
    have hb₁nQb : (⟨hb₁, hb₁A⟩ : AAb) ∉ Qb := fun h => (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hQb _).1 h (hRbQ ▸ hUb₁)
    have ha₁nQ : a₁ ∉ Q := by
      intro h
      rw [memQ, ha₁eq, memQbar] at h
      exact hb₁nQb h
    have hUa₁ : IsUnitIn (localizationAt AA Q) (a₁ : K₃) := not_not.1 ((NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hQP a₁).not.1 ha₁nQ)
    let g : AA := a₁ * ⟨h₂, h₂A⟩
    let hb : AAb := ⟨hb₁, hb₁A⟩ * b₂
    have hg0' : (a₁ : K₃) * h₂ ≠ 0 := mul_ne_zero ha₁0 h₂0
    have hg0 : (g : K₃) ≠ 0 := hg0'
    have hb0' : hb₁ * (b₂ : Kb) ≠ 0 := mul_ne_zero hb₁0 hb₂0
    have hb0 : (hb : Kb) ≠ 0 := hb0'
    have hgeq : eκ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb := by
      rw [map_mul, map_mul, ha₁eq, hb₂eq, ← map_mul]
    have hgpc : (g : K₃) ∈ F₃.G.pc (l₁ + l₂) := F₃.G.mul _ _ _ _ ha₁pc h₂pc
    have hbpc : (hb : Kb) ∈ Fb.G.pc (l₁ + l₂) := Fb.G.mul _ _ _ _ hb₁pc hb₂pc
    have hgU : IsUnitIn (localizationAt AA Q) (g : K₃) := NormalAffineChart.IsUnitIn.mul hUa₁ hU₂
    have hRaway : localizationAt AA Q ∈ spec (adjoinInverse AA (g : K₃)) := AwayLocalization.mem_spec_away_of_isUnitIn g.2 hg0 hRA hgU
    have hzhg : (zh.A : Set K₃) ⊆ adjoinInverse AA (g : K₃) := fun x hx => adjoinInverse_le_mul_left a₁.2 hg0' (hzh hx)
    obtain ⟨D, hFr, hT, -, hDRb, -, hRbin⟩ := hDC K₃ Kb jj r F₃ Fb AA AAb α X Xb eκ hIn zh hZH hco g hb (l₁ + l₂)
      hgpc hbpc hg0 hb0 hgeq hzhg ⟨_, hRaway, hbdR⟩
    have hUhb : IsUnitIn Rb (hb : Kb) := NormalAffineChart.IsUnitIn.mul hUb₁ hUb₂
    have hRbaway : Rb ∈ spec (adjoinInverse AAb (hb : Kb)) := AwayLocalization.mem_spec_away_of_isUnitIn hb.2 hb0 hRbA hUhb
    refine ⟨zh, hz, D, hFr, hRbin Rb hRbaway hbd, fun R'' hR'' => hAbO ?_, hT⟩
    obtain ⟨hR''A, hR''u⟩ := AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hb.2 hb0 (hDRb hR'')
    have hle : Ab' ≤ R'' := fun x hx => AwayLocalization.away_le (NormalAffineChart.le_of_mem_spec hR''A) hR''u.2.2
      (adjoinInverse_le_mul_right b₂.2 hb0' (hAbg hx))
    exact mem_spec_of_le_of_spec_subset hAbsub hR''A hle

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
