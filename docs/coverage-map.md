# Coverage map data: Earth science

Date: 2 Dec 2026.
Repo: richardsondx/lean-earth-science.
Bench: 50 problems, 7 subfields, each problem in exactly one subfield and exactly one set.
Counts: Science in Lean covers 50. Other Lean work covers 0. Neither covers (the gap) 0. Total 50.

## Minerals and rocks (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 1 | Mineral hardness order, Mohs scale | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02, mohsHardness, mohsScale, scratches, mohs_order_chain, mohs_hardness_bounds |
| 2 | Rock cycle transitions | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02, RockStage, canBecome, rock_cycle_loop, no_self_transition |
| 3 | Igneous texture from cooling rate | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02, textureOf, isIntrusive, slow_cooling_coarse, coarse_iff_slow, textures_all_distinct |
| 4 | Sediment grain size classes | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02, GrainClass, grainRank, classifyGrain, grain_order_chain, classify_sand, classify_boundary_two |
| 5 | Metamorphic grade order | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave2, MetaRock, metaGrade, metaSequence, higherGrade, meta_grade_chain, meta_grade_bounds |
| 6 | Crystal system count | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave2, CrystalSystem, symmetryRank, crystalSystems, crystal_system_count, symmetry_chain, symmetry_bounds |
| 7 | Silicate structure classes | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave2, SilicateClass, sharedOxygensTimesTwo, polymerRank, silicateClasses, silicate_class_count, polymer_chain, shared_bounds |

## Plate tectonics (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 8 | Plate boundary types and motion | Science in Lean covers | richardsondx/lean-earth-science, Floor.lean landed file, PlateBoundary.movesApart, divergent proved true, convergent proved false |
| 9 | Seafloor spreading age from distance | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave2, seafloorAge, seafloor_age_at_ridge, seafloor_age_example, seafloor_age_of_multiple, seafloor_age_double, seafloor_age_mono |
| 10 | Subduction angle and trench position | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave3, DipRegime, dipAngleDeg, slabDepth, trenchToDepthDist, dip_angle_chain, slab_depth_at_trench, steep_deeper_than_shallow, trench_position_by_dip |
| 11 | Continental drift fit | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave3, Landmass, fitsWith, driftSeparation, south_america_fits_africa, fits_symmetric, no_self_fit, drift_separation_example |
| 12 | Hotspot track age order | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave3, HotspotIsland, islandDistanceKm, islandAgeMyr, hotspotTrack, island_distance_chain, island_age_chain, midway_oldest_and_farthest |
| 13 | Mountain building from collision | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave3, TectonicSetting, crustThicknessKm, peakHeightM, buildsMountains, thickenedCrust, crust_thickness_chain, peak_height_chain, thickened_matches_collision |
| 14 | Magnetic stripe symmetry | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave4, RidgeSide, MagneticPolarity, stripeDistanceKm, stripeAgeMyr, stripePolarity, stripe_age_symmetric, stripe_polarity_symmetric, stripe_age_from_distance |

## Earth interior and earthquakes (8)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 15 | Earth layer order and depth | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave4, EarthLayer, layerRank, layerTopKm, layerBottomKm, layerThicknessKm, earthLayers, layer_top_chain, layers_contiguous, layer_thickness_sum |
| 16 | Seismic wave shadow zones | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave4, inPShadow, pWaveArrives, sWaveArrives, waves_arrive_near, waves_absent_in_shadow, shadow_zone_edges, s_absent_in_p_shadow |
| 17 | Earthquake magnitude energy step | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave4, quakeEnergyUnits, energy_mag_two, energy_step, energy_two_steps, energy_pos, energy_grows |
| 18 | Fault slip types | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave5, FaultType, verticalSlipCm, horizontalSlipCm, faultFromVerticalSlip, vertical_slip_chain, classify_own_slip |
| 19 | Tsunami speed from water depth | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave5, tsunamiSpeedSq, tsunami_speed_examples, tsunami_speed_sq_deep, tsunami_speed_sq_mono, tsunami_speed_sq_double |
| 20 | Isostasy balance | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave5, crustDensityTenth, mantleDensityTenth, rootDepthKm, crustWithRootKm, airy_balance, root_depth_mono, crust_with_root_example |
| 21 | Mantle convection cells | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave5, FlowStage, nextFlow, verticalMotion, cellWidthKm, cellsAlong, convection_loop, convection_loop_four_steps, cell_width_equals_depth |
| 22 | Core heat flow share | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave6, totalHeatFlowTW, coreHeatFlowTW, mantleCrustHeatFlowTW, coreHeatSharePercent, heat_flow_parts_sum, core_heat_share_example, core_less_than_half_total, core_share_chain |

## Weathering, soils and rivers (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 23 | Weathering reaction of limestone | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave6, weatheringCaLeft, weatheringCLeft, weatheringOLeft, weatheringChargeRight, weathering_atoms_balanced, weathering_charge_balanced, weathering_doubled_balanced |
| 24 | Soil horizon order | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave6, SoilHorizon, horizonRank, soilHorizons, horizonBelow, soil_horizon_count, horizon_order_chain, horizon_rank_bounds |
| 25 | River discharge from area and speed | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave6, riverDischarge, discharge_example, discharge_zero_area, discharge_zero_speed, discharge_comm, discharge_double_area, discharge_double_speed, discharge_mono_area |
| 26 | Flood recurrence interval | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave7, floodRecurrenceInterval, floodAnnualPercent, flood_recurrence_example, flood_recurrence_ranks, flood_annual_percent_chain, flood_recurrence_exact |
| 27 | Delta formation order | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave7, DeltaStage, deltaRank, deltaSequence, delta_order_chain, delta_rank_bounds, transport_before_deposition |
| 28 | Groundwater flow direction, Darcy law | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave7, darcyFlux, darcyFlow, groundwaterFlowsTo, darcy_flux_example, darcy_flow_example, darcy_flux_mono_conductivity, groundwater_direction |
| 29 | Erosion rate from slope | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave7, erosionRateMmPerYear, erosion_examples, erosion_rate_chain, erosion_double_slope, erosion_mono |

## Oceans and atmosphere basics (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 30 | Ocean layer temperature order | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave8, OceanLayer, oceanLayerTempC, oceanLayers, ocean_temp_chain, ocean_temp_bounds |
| 31 | Tide cycle timing | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave8, highTideIntervalMin, highTideTimeMin, high_tide_times, tide_cycle_two_intervals, high_tide_step |
| 32 | Coriolis turn direction | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave8, Hemisphere, TurnDirection, coriolisTurn, coriolis_northern_right, coriolis_southern_left, coriolis_turns_distinct |
| 33 | Ocean current gyre direction | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave8, GyreRotation, gyreRotation, gyre_northern_clockwise, gyre_southern_counterclockwise, gyre_rotations_opposite, gyre_matches_coriolis |
| 34 | Salinity from evaporation balance | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave9, salinityPpt, waterAfterBalance, salinityAfterBalance, salinity_example, salinity_rises_with_evaporation, salinity_mono_salt |
| 35 | Wave height from fetch | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave9, waveHeightM, wave_height_example, wave_height_chain, wave_height_mono, wave_height_of_multiple |
| 36 | Air pressure drop with height | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave9, pressureDropHPa, airPressureHPa, pressure_at_sea_level, pressure_example, pressure_chain, pressure_mono |

## Glaciers, geologic time and dating (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 37 | Glacier mass balance sign | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-02-wave9, glacierBalanceCm, GlacierTrend, glacierTrend, glacier_balance_sign, glacier_trend_matches_balance_sign |
| 38 | Ice core layer counting | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-03, iceAgeYears, deeperIceAgeYears, ice_age_example, ice_age_mono, ice_age_add, ice_age_zero_iff |
| 39 | Radiometric decay dating | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-03, parentRemaining, daughterFormed, parent_remaining_examples, parent_remaining_chain, parent_remaining_of_multiple, daughter_formed_example |
| 40 | Half-life age equation | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-03, halfLifeAgeYears, remainingDenominator, halfLivesElapsed, half_life_age_carbon_example, half_life_age_mono, remaining_denominator_step, half_lives_elapsed_of_multiple |
| 41 | Fossil succession order | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-03, FossilFauna, fossilRank, fossilSuccession, faunaOlderThan, fossil_order_chain, fossil_rank_bounds, fauna_older_iff_rank |
| 42 | Unconformity time gap | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-03-wave3, unconformityGapMyr, hasUnconformity, unconformity_gap_example, unconformity_gap_zero, unconformity_gap_add_back, unconformity_gap_mono |
| 43 | Sea level from ice volume | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-03-wave3, seaLevelRise, sea_level_rise_no_ice, sea_level_rise_example, sea_level_rise_of_multiple, sea_level_rise_double, sea_level_rise_mono |

## Hazards, maps and planets (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 44 | Landslide slope threshold | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-03-wave3, landslideThresholdDeg, landslideLikely, slopeStable, slopeExcessDeg, slope_threshold_boundary, landslide_likely_mono |
| 45 | Volcano explosivity index order | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-03-wave3, VeiClass, veiIndex, veiVolumeScale, veiScale, veiBigger, vei_order_chain, vei_index_bounds, vei_no_self_bigger |
| 46 | Remote sensing band ratio | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-03-wave5, bandRatio, bandDifference, denseVegetation, band_ratio_example, band_ratio_of_multiple, band_ratio_double, band_ratio_mono |
| 47 | Map projection distortion | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-03-wave5, MapProjection, preservesAngles, preservesAreas, mercatorScalePercent, mapProjections, no_projection_preserves_both, mercator_scale_chain, mercator_scale_sixty_double |
| 48 | Contour line elevation rule | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-03-wave5, contourElevationM, contourLinesCrossed, contour_elevation_at_base, contour_elevation_step, contour_lines_rise, contour_elevation_mono, contour_lines_crossed_of_multiple |
| 49 | Planetary crust types | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-03-wave5, CrustType, CrustRock, crustTypeThicknessKm, crustTypeDensityTenth, crustTypeRock, crustTypes, crust_thickness_type_chain, oceanic_thinner_and_denser, crust_density_chain, crust_type_bounds |
| 50 | Impact crater scaling | Science in Lean covers | richardsondx/lean-earth-science, Core.lean file on branch steward/coverage-2026-12-03-wave5, craterDiameterKm, craterDepthKm, crater_diameter_example, crater_diameter_chicxulub, crater_depth_formula, crater_diameter_mono, crater_diameter_double, crater_diameter_five_times_depth |

## Counting rule

Rule: ours means a landed Science in Lean library states the bench task or a recorded schema form of that bench task's class. Other Lean means a named Lean project outside Science in Lean holds a library start for that bench domain. Neither means the rest. Each problem sits in exactly one set. Source: the bench is defined by Science in Lean for this field, from COVERAGE-EARTH-SCIENCE.md and standard textbook structure, 2 Dec 2026. There is no OpenRSI bench for this field, and no external bench is implied.
