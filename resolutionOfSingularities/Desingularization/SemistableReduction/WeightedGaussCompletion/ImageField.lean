import Desingularization.SemistableReduction.WeightedGaussCompletion.DifferenceQuotientFormula
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (F : AffinoidFrames.OrthonormalFlagFrame T) (Δ : AffinoidFrames.FramedDatum F) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (htc : ∀ x, constantCoeff (tay' x) = x) (z : Fin j → T.K')

def etaToAmbient : K →+* T.KK := (η : K →+* P).codRestrict T.KK T.L_le

noncomputable def thetaImageField : Subfield G.E := ((taylorEmbedding T G).comp (etaToAmbient T)).fieldRange

lemma mem_thetaImageField_iff (x : G.E) : x ∈ thetaImageField T G ↔ ∃ h, x = G.ψ ⟨T.Φ h, (G.O_eq _).2 (isBounded_tangent T h)⟩ := by
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨h, taylorEmbedding_algHom T G h⟩
  · rintro ⟨h, rfl⟩; exact ⟨h, taylorEmbedding_algHom T G h⟩

lemma thetaGen_mem_thetaImageField (l : Fin Δ.Fr.m) : thetaGen T F Δ G l ∈ thetaImageField T G := ⟨F.h (Fin.cast Δ.em l), rfl⟩

noncomputable def constFieldMap : Subfield G.E := (constField T G G').map (extensionHomRange T G G').subtype

lemma mem_constFieldMap_iff (x : G.E) : x ∈ constFieldMap T G G' ↔ ∃ c, x = G.ψ (algebraMap P G.O c) := by
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, coe_constMap T G G' c⟩
  · rintro ⟨c, rfl⟩; exact ⟨constMap T G G' c, constMap_mem_constField T G G' c, coe_constMap T G G' c⟩

include hte htc in
lemma map_coeffField_le_sup_closure (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1) (θ₀ : T.K')
    (hB : Δ.Fr.B ≤ closurePerfectAdjoin T z ⊔ Subfield.closure {θ₀}) :
    Δ.Fr.B.map (thetaCoeffField T G G' tay' htl) ≤
      closureConstAdjoinDiffQuotient T G G' tay' htl z ⊔ Subfield.closure {thetaCoeffField T G G' tay' htl θ₀} := by
  rw [Subfield.map_le_iff_le_comap]
  refine hB.trans (sup_le (fun x hx => ?_) (Subfield.closure_le.mpr ?_))
  · exact (le_sup_left : closureConstAdjoinDiffQuotient T G G' tay' htl z ≤ _) (thetaCoeffField_mem_closureConstAdjoinDiffQuotient T G G' tay' htl hte htc z hz1 x hx)
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change thetaCoeffField T G G' tay' htl θ₀ ∈ closureConstAdjoinDiffQuotient T G G' tay' htl z ⊔ Subfield.closure {thetaCoeffField T G G' tay' htl θ₀}
    exact (le_sup_right : Subfield.closure {thetaCoeffField T G G' tay' htl θ₀} ≤
      closureConstAdjoinDiffQuotient T G G' tay' htl z ⊔ Subfield.closure {thetaCoeffField T G G' tay' htl θ₀}) (Subfield.subset_closure rfl)

include hte htc in
theorem isAlgebraic_of_mem_thetaImageField (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1) {i : ℕ} (τ : Fin i → P) (hτ : ∀ l, τ l ∈ T.KK)
    (halg : ∀ h : K, IsAlgebraic ((closurePerfectAdjoin T z).map T.K'.subtype ⊔ Subfield.closure (Set.range τ) :
      Subfield P) (η h)) (y : G.E) (hy : y ∈ thetaImageField T G) :
    IsAlgebraic ((closureConstAdjoinDiffQuotient T G G' tay' htl z).map (extensionHomRange T G G').subtype ⊔
      Subfield.closure (Set.range fun l => taylorEmbedding T G ⟨τ l, hτ l⟩) : Subfield G.E) y := by
  obtain ⟨h, rfl⟩ := hy
  set A₀ : Subfield P := (closurePerfectAdjoin T z).map T.K'.subtype ⊔ Subfield.closure (Set.range τ)
  set A₁ : Subfield G.E := (closureConstAdjoinDiffQuotient T G G' tay' htl z).map (extensionHomRange T G G').subtype ⊔
      Subfield.closure (Set.range fun l => taylorEmbedding T G ⟨τ l, hτ l⟩)
  have hA : A₀ ≤ T.KK := sup_le (by rintro _ ⟨x, _, rfl⟩; exact T.le₂ x.2)
    (Subfield.closure_le.mpr (by rintro _ ⟨l, rfl⟩; exact hτ l))
  have hS : A₀ ≤ (A₁.comap (taylorEmbedding T G)).map T.KK.subtype := by
    refine sup_le ?_ (Subfield.closure_le.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨coeffFieldInclusion T x, ?_, rfl⟩
      change taylorEmbedding T G (coeffFieldInclusion T x) ∈ A₁
      rw [show taylorEmbedding T G (coeffFieldInclusion T x) = ((thetaCoeffField T G G' tay' htl x : extensionHomRange T G G') : G.E) from
        (coe_thetaCoeffField T G G' tay' htl hte x).symm]
      exact (le_sup_left : _ ≤ A₁) ⟨_, thetaCoeffField_mem_closureConstAdjoinDiffQuotient T G G' tay' htl hte htc z hz1 x hx, rfl⟩
    · rintro _ ⟨l, rfl⟩
      refine ⟨⟨τ l, hτ l⟩, ?_, rfl⟩
      exact (le_sup_right : _ ≤ A₁) (Subfield.subset_closure ⟨l, rfl⟩)
  have hAB : ∀ a (ha : a ∈ A₀), taylorEmbedding T G ⟨a, hA ha⟩ ∈ A₁ := by
    intro a ha
    obtain ⟨b, hb, hba⟩ := hS ha
    have : b = ⟨a, hA ha⟩ := Subtype.ext hba
    rw [← this]; exact hb
  exact isAlgebraic_map_of_isAlgebraic T.KK (taylorEmbedding T G) A₀ hA A₁ hAB (η h) (T.L_le h) (halg h)
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
