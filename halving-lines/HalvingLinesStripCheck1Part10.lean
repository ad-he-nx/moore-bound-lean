module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk80 : stripCertificateChunkCheck30 1 stripCertificate1 20480 = true := by
  decide +kernel

theorem stripCertificate1_chunk81 : stripCertificateChunkCheck30 1 stripCertificate1 20736 = true := by
  decide +kernel

theorem stripCertificate1_chunk82 : stripCertificateChunkCheck30 1 stripCertificate1 20992 = true := by
  decide +kernel

theorem stripCertificate1_chunk83 : stripCertificateChunkCheck30 1 stripCertificate1 21248 = true := by
  decide +kernel

theorem stripCertificate1_chunk84 : stripCertificateChunkCheck30 1 stripCertificate1 21504 = true := by
  decide +kernel

theorem stripCertificate1_chunk85 : stripCertificateChunkCheck30 1 stripCertificate1 21760 = true := by
  decide +kernel

theorem stripCertificate1_chunk86 : stripCertificateChunkCheck30 1 stripCertificate1 22016 = true := by
  decide +kernel

theorem stripCertificate1_chunk87 : stripCertificateChunkCheck30 1 stripCertificate1 22272 = true := by
  decide +kernel

end HalvingLines
