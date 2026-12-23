module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk240 : stripCertificateChunkCheck30 1 stripCertificate1 61440 = true := by
  decide +kernel

theorem stripCertificate1_chunk241 : stripCertificateChunkCheck30 1 stripCertificate1 61696 = true := by
  decide +kernel

theorem stripCertificate1_chunk242 : stripCertificateChunkCheck30 1 stripCertificate1 61952 = true := by
  decide +kernel

theorem stripCertificate1_chunk243 : stripCertificateChunkCheck30 1 stripCertificate1 62208 = true := by
  decide +kernel

theorem stripCertificate1_chunk244 : stripCertificateChunkCheck30 1 stripCertificate1 62464 = true := by
  decide +kernel

theorem stripCertificate1_chunk245 : stripCertificateChunkCheck30 1 stripCertificate1 62720 = true := by
  decide +kernel

end HalvingLines
